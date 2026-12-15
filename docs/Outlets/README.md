# Weirs and orifices in plain English (planned)

Lean folder: `StormwaterLean/Outlets/`. Sources: FHWA HEC-22 Ch. 8, HDS-5; Bernoulli's equation.
Status: not started. Lemma names are provisional.

## Planned intermediate results

| Planned lemma | Statement | Plain English |
|---|---|---|
| `torricelli` | Bernoulli with still upstream water gives `v = √(2 g h)` | Velocity from head |
| `orificeQ` (def) | `Q = C A √(2 g h)` | Orifice equation, with discharge coefficient C |
| `orificeQ_mono_h`, `orificeQ_zero` | increases with head; zero at zero head | More head, more flow |
| `weir_by_integration` | `∫₀ᴴ C L √(2 g y) dy = (2/3) C L √(2g) H^{3/2}` | Weir equation from integrating thin orifices over the nappe |
| `weirQ` (def) | `Q = Cw L H^{3/2}` | Weir equation |
| `weirQ_mono_H`, `weirQ_mono_L` | monotone in head and length | Longer or higher-head weirs pass more flow |
| `vnotchQ` | `Q = (8/15) C √(2g) tan(θ/2) H^{5/2}` by integration | V-notch weir |
| `composite_mono` | sum of monotone outlet curves is monotone | A multi-stage riser is still monotone in head |
| `outflow_continuous` | continuity of the combined curve when assumed at transitions | Needed by routing |

## Planned network

```mermaid
graph TD
  classDef plan fill:#ffffff,stroke:#999,stroke-dasharray:4 3
  torricelli:::plan --> orificeQ:::plan --> orificeQ_mono_h:::plan
  torricelli --> weir_by_integration:::plan --> weirQ:::plan --> weirQ_mono_H:::plan
  torricelli --> vnotchQ:::plan
  orificeQ_mono_h --> composite_mono:::plan
  weirQ_mono_H --> composite_mono
  composite_mono --> outflow_continuous:::plan
```
