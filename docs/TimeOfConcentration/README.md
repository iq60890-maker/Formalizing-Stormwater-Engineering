# Time of concentration in plain English (planned)

Lean folder: `StormwaterLean/TimeOfConcentration/`. Sources: TR-55 (1986) Chapter 3; NEH 630 Ch. 15.
Status: not started. Lemma names are provisional.

`Tc` is the time for water to travel from the hydraulically most distant point to the outlet,
computed as the sum of travel times over sheet, shallow concentrated and channel flow segments.

## Planned intermediate results

| Planned lemma | Statement | Plain English |
|---|---|---|
| `Tt` (def) | travel time `Tt = L / (3600 V)` | Time = length / velocity |
| `Tt_pos`, `Tt_mono_L`, `Tt_anti_V` | `Tt > 0`; increases with length; decreases with velocity | Longer or slower paths take longer |
| `sheetTt` (def) | `Tt = 0.007 (nL)^0.8 / (P₂^0.5 s^0.4)` (TR-55 Eq. 3-3) | Sheet flow over the first ≤ 100 ft |
| `sheetTt_derivation` | Eq. 3-3 follows from the kinematic wave with Manning friction and constant rainfall intensity | Where the 0.007 and the exponents come from |
| `sheetTt_mono_n`, `_mono_L`, `_anti_slope`, `_anti_P2` | monotonicity in each input | Rougher, longer, flatter or drier gives slower sheet flow |
| `shallowV` (def) | `V = 16.1345 √s` (unpaved), `20.3282 √s` (paved) | Shallow concentrated flow velocity |
| `shallowV_paved_gt_unpaved` | paved velocity exceeds unpaved at equal slope | Pavement speeds up flow |
| `manningV` (def) | `V = 1.49 R^{2/3} s^{1/2} / n` | Channel velocity |
| `manningV_mono_R`, `_anti_n` | increases with hydraulic radius, decreases with roughness | Bigger, smoother channels are faster |
| `Tc` (def) | `Tc = Σ Ttᵢ` over segments | Total travel time |
| `Tc_append` | `Tc (path₁ ++ path₂) = Tc path₁ + Tc path₂` | Travel times add along the flow path |
| `Tc_ge_segment` | `Tc` ≥ each segment's `Tt` | No segment takes longer than the whole path |

## Planned network

```mermaid
graph TD
  classDef plan fill:#ffffff,stroke:#999,stroke-dasharray:4 3
  Tt:::plan --> Tt_pos:::plan & Tt_mono_L:::plan & Tt_anti_V:::plan
  sheetTt_derivation:::plan --> sheetTt:::plan --> sheetTt_monotonicity:::plan
  shallowV:::plan --> shallowV_paved_gt_unpaved:::plan
  manningV:::plan --> manningV_mono_R:::plan
  Tt --> Tc:::plan
  sheetTt --> Tc
  shallowV --> Tc
  manningV --> Tc
  Tc --> Tc_append:::plan --> Tc_ge_segment:::plan
  Tt_pos --> Tc_ge_segment
```
