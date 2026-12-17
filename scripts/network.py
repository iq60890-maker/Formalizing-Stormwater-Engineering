"""Theorem networks: build/decls.json -> per-topic Mermaid + Graphviz diagrams.

For each topic folder under StormwaterLean/ (NRCS, TimeOfConcentration, ...) writes
  docs/<Topic>/network.md    Mermaid diagram (renders on GitHub) + declaration table
  docs/<Topic>/network.svg   Graphviz rendering (also .png) (for the paper and website)
  docs/<Topic>/network_<File>.svg/.png   one image per Lean file (one step), with the
                              declarations it uses from earlier files shown as grey nodes
An arrow A -> B means "B is stated or proved using A".

Usage:  python3 scripts/network.py [build/decls.json]
"""
import json
import shutil
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

DEF_FILL, THM_FILL, EDGE = "#dbe9fb", "#fde3d5", "#666666"

# Topics whose network images are written as PNG only (no SVG copy), at Eswar's request.
PNG_ONLY = {"UnitHydrograph", "StageStorage"}


def topic_of(module: str) -> str:
    parts = module.split(".")
    return parts[1] if len(parts) > 1 else "Root"


def short(name: str) -> str:
    return name.split(".")[-1]


def node_id(name: str) -> str:
    return name.replace(".", "_").replace("'", "_p")


AUTO = {"rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorElim", "elim",
        "ctorIdx", "brecOn", "below"}


def is_auto(d, all_decls):
    """Compiler-generated companions of an inductive type (recursors, `noConfusion`, ...):
    still audited for axioms, but left out of the diagrams."""
    return d["kind"] != "theorem" and short(d["name"]) in AUTO and not d.get("doc")


def reduce_edges(decls, names):
    """Transitive reduction: drop A -> C when A -> ... -> C already exists.
    Keeps the diagram readable; the table below still lists every direct use."""
    deps = {d["name"]: {x for x in d["deps"] if x in names} for d in decls}

    def reach(start):
        seen, todo = set(), list(deps.get(start, ()))
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo.extend(deps.get(n, ()))
        return seen

    return {n: {a for a in ds if not any(a in reach(b) for b in ds - {a})}
            for n, ds in deps.items()}


def mermaid(decls, names):
    by_file = defaultdict(list)
    for d in decls:
        by_file[d["module"]].append(d)
    lines = ["```mermaid", "graph TD",
             f"  classDef def fill:{DEF_FILL},stroke:#257de0,color:#191919",
             f"  classDef thm fill:{THM_FILL},stroke:#f47230,color:#191919"]
    for mod, ds in by_file.items():
        lines.append(f"  subgraph {node_id(mod)}[\"{mod}\"]")
        for d in ds:
            label = ("def " if d["kind"] == "def" else "") + short(d["name"])
            shape = f'["{label}"]' if d["kind"] == "def" else f'("{label}")'
            cls = "def" if d["kind"] == "def" else "thm"
            lines.append(f"    {node_id(d['name'])}{shape}:::{cls}")
        lines.append("  end")
    red = reduce_edges(decls, names)
    for d in decls:
        for dep in sorted(red[d["name"]]):
            lines.append(f"  {node_id(dep)} --> {node_id(d['name'])}")
    lines.append("```")
    return "\n".join(lines)


def graphviz(decls, names, out_svg: Path, formats=("svg", "png")):
    if not shutil.which("dot"):
        print("  (graphviz `dot` not found; skipping SVG)")
        return
    g = ['digraph G {', '  rankdir=TB; bgcolor="white";',
         '  node [fontname="Helvetica", fontsize=11, color="#999999", style=filled];',
         f'  edge [color="{EDGE}", arrowsize=0.6];']
    for d in decls:
        is_def = d["kind"] == "def"
        g.append(f'  "{d["name"]}" [label="{("def " if is_def else "") + short(d["name"])}", '
                 f'shape={"box" if is_def else "box, style=\"rounded,filled\""}, '
                 f'fillcolor="{DEF_FILL if is_def else THM_FILL}"];')
    red = reduce_edges(decls, names)
    for d in decls:
        for dep in sorted(red[d["name"]]):
            g.append(f'  "{dep}" -> "{d["name"]}";')
    g.append("}")
    src = "\n".join(g)
    for fmt in formats:
        subprocess.run(["dot", f"-T{fmt}", "-Gdpi=150", "-o", str(out_svg.with_suffix("." + fmt))],
                       input=src, text=True, check=True)


def graphviz_file(mod_decls, by_name, out_png: Path, formats=("svg", "png")):
    """One step's network: the declarations of one Lean file, plus the project
    declarations from other files that they use directly (grey, dashed)."""
    if not shutil.which("dot"):
        return
    own = {d["name"] for d in mod_decls}
    red = reduce_edges(mod_decls, own)
    ext = sorted({x for d in mod_decls for x in d["deps"] if x not in own and x in by_name})
    g = ['digraph G {', '  rankdir=TB; bgcolor="white";',
         '  node [fontname="Helvetica", fontsize=11, color="#999999", style=filled];',
         f'  edge [color="{EDGE}", arrowsize=0.6];']
    for n in ext:
        g.append(f'  "{n}" [label="{short(n)}", shape=box, style="rounded,dashed,filled", '
                 f'fillcolor="#f2f2f2", fontcolor="#666666"];')
    for d in mod_decls:
        is_def = d["kind"] == "def"
        g.append(f'  "{d["name"]}" [label="{("def " if is_def else "") + short(d["name"])}", '
                 f'shape={"box" if is_def else "box, style=\"rounded,filled\""}, '
                 f'fillcolor="{DEF_FILL if is_def else THM_FILL}"];')
    for d in mod_decls:
        for dep in sorted(red[d["name"]]):
            g.append(f'  "{dep}" -> "{d["name"]}";')
        for dep in sorted(x for x in d["deps"] if x in ext):
            g.append(f'  "{dep}" -> "{d["name"]}" [style=dashed, color="#aaaaaa"];')
    g.append("}")
    src = "\n".join(g)
    for fmt in formats:
        subprocess.run(["dot", f"-T{fmt}", "-Gdpi=150", "-o", str(out_png.with_suffix("." + fmt))],
                       input=src, text=True, check=True)


def table(decls):
    rows = ["| Declaration | Kind | Source | Uses |", "|---|---|---|---|"]
    for d in decls:
        path = d["module"].replace(".", "/") + ".lean"
        uses = ", ".join(f"`{short(x)}`" for x in d["deps"]) or "none"
        rows.append(f"| `{d['name']}` | {d['kind']} | [{path}:{d['line']}](../../{path}#L{d['line']}) | {uses} |")
    return "\n".join(rows)


def main():
    src = Path(sys.argv[1] if len(sys.argv) > 1 else "build/decls.json")
    data = json.loads(src.read_text())
    topics = defaultdict(list)
    for d in data["declarations"]:
        if is_auto(d, data["declarations"]):
            continue
        topics[topic_of(d["module"])].append(d)
    for topic, decls in sorted(topics.items()):
        names = {d["name"] for d in decls}
        fmts = ("png",) if topic in PNG_ONLY else ("svg", "png")
        outdir = Path("docs") / topic
        outdir.mkdir(parents=True, exist_ok=True)
        n_thm = sum(d["kind"] == "theorem" for d in decls)
        md = [f"# {topic}: theorem network",
              "",
              "_Generated by `scripts/network.py` from the compiled Lean code. Do not edit by hand._",
              "",
              f"{len(decls) - n_thm} definitions (blue boxes) and {n_thm} theorems (orange, rounded). "
              "An arrow A → B means B is stated or proved using A. Arrows implied by a longer chain "
              "are omitted for readability; the table lists every direct use.",
              "",
              mermaid(decls, names),
              "",
              f"![Theorem network](network.{fmts[0]})",
              "",
              "## Declarations",
              "",
              table(decls),
              ""]
        (outdir / "network.md").write_text("\n".join(md))
        graphviz(decls, names, outdir / "network.svg", fmts)
        by_name = {d["name"]: d for d in data["declarations"]}
        by_mod = defaultdict(list)
        for d in decls:
            by_mod[d["module"]].append(d)
        for mod, mds in by_mod.items():
            graphviz_file(mds, by_name, outdir / f"network_{mod.split('.')[-1]}.png", fmts)
        print(f"  {topic}: {len(decls)} declarations -> {outdir}/network.md")


if __name__ == "__main__":
    main()
