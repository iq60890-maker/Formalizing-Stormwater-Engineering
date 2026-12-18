# Releasing a version and archiving it on Zenodo

These steps are done by the repository owner in the GitHub and Zenodo web pages. They turn the
`main` branch into a citable release with a DOI, which fills the `[REPOSITORY_URL]` and
`[ZENODO_DOI]` placeholders in `paper/stormwaterlean-paper.tex`.

## 1. Check that `main` is green

Open the repository's **Actions** tab and confirm that the latest CI run on `main` passed (build,
`sorry` scan, axiom audit, networks and figures).

## 2. Make the repository public

Zenodo archives only public repositories.

1. On GitHub open the repository, then **Settings → General**.
2. Scroll to **Danger Zone → Change repository visibility → Change visibility → Make public**, and
   confirm.

Optional, same page: rename the repository (for example to `stormwater-lean`) before making it
public, so the archived URL is final. GitHub redirects the old URL, but the paper should use the
new one.

## 3. Connect the repository to Zenodo

1. Go to <https://zenodo.org> and choose **Log in → Log in with GitHub**; authorize Zenodo.
2. Open the account menu → **GitHub** (<https://zenodo.org/account/settings/github/>).
3. Click **Sync now** if the repository is not listed, then turn its switch **On**.

From now on every GitHub *release* (not every tag) is archived by Zenodo with its own DOI.
Zenodo reads `CITATION.cff` for the title, author, license and keywords.

## 4. Create the v1.0.0 release

1. On GitHub open **Releases → Draft a new release**.
2. **Choose a tag** → type `v1.0.0` → **Create new tag on publish**; target `main`.
3. Title: `v1.0.0`. Description, for example:
   "First public release, accompanying the paper *Formalizing NRCS Stormwater Hydrology Standards
   in Lean 4*. Six modules (curve-number runoff, time of concentration, unit hydrograph,
   stage-storage, weirs and orifices, routing); no `sorry`; axiom audit clean."
4. Click **Publish release**.

## 5. Get the DOI

1. Within a few minutes the release appears on Zenodo's GitHub page with a DOI badge.
2. Zenodo gives two DOIs: one for this version, and a *concept* DOI that always resolves to the
   latest version. Cite the **version DOI** in the paper, so readers get exactly the code that was
   checked.

## 6. Fill in the placeholders

1. In `paper/stormwaterlean-paper.tex`, replace `[REPOSITORY_URL]` with the repository URL and
   `[ZENODO_DOI]` with the version DOI (as `https://doi.org/10.5281/zenodo.NNNNNNN`), then rebuild
   the PDF.
2. In `CITATION.cff`, uncomment and fill in `doi:` and `date-released:`.
3. Optionally add the Zenodo DOI badge to `README.md`.

These edits come after the tag, so they are not in the archived v1.0.0 itself; that is normal. If
the archive should contain the final paper too, publish a `v1.0.1` release after the edits; Zenodo
gives it its own DOI under the same concept DOI.
