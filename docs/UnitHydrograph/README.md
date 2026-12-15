# Unit hydrograph in plain English (planned)

Lean folder: `StormwaterLean/UnitHydrograph/`. Sources: NEH 630 Chapter 16; TR-20.
Status: not started. Lemma names are provisional.

## Planned intermediate results

| Planned lemma | Statement | Plain English |
|---|---|---|
| `triangularUH` (def) | triangle with time to peak `Tp`, recession `1.67 Tp` | The NRCS triangular approximation |
| `triangle_volume` | area of the triangle = `qp (Tp + Tr) / 2` | Volume under the hydrograph |
| `peak_of_unit_volume` | setting volume = 1 in over area `A` gives `qp = K A Q / Tp` | Peak flow is fixed by volume and shape |
| `PRF_484` | with mi², in, hr, ft³/s units and `Tr = 1.67 Tp`, `K = 484` (to the stated rounding) | Where the famous 484 comes from |
| `PRF_general` | `K = 645.33 · 2 / (1 + Tr/Tp)` | Other peak rate factors (e.g. 300 for flat areas) follow the same formula |
| `Tp_of_Tc` | `Tp = ΔD/2 + 0.6 Tc` (lag = 0.6 Tc) | Linking to time of concentration |
| `conv` (def) | discrete convolution `Qₙ = Σ Pₑ,ₖ Uₙ₋ₖ` | Composite hydrograph from rainfall excess |
| `conv_add`, `conv_smul` | `conv (P + P') = conv P + conv P'`, `conv (c·P) = c · conv P` | Superposition: hydrographs of storm pieces add up |
| `conv_sum` | `Σ Qₙ = (Σ Pₑ,ₖ)(Σ Uⱼ)` | Volume in = volume out |
| `conv_nonneg` | non-negative inputs give non-negative flows | No negative flow |
| `conv_peak_le` | peak of `Q` ≤ (Σ Pₑ) · peak of `U` | Bound on the peak flow |

## Planned network

```mermaid
graph TD
  classDef plan fill:#ffffff,stroke:#999,stroke-dasharray:4 3
  triangularUH:::plan --> triangle_volume:::plan --> peak_of_unit_volume:::plan --> PRF_484:::plan
  peak_of_unit_volume --> PRF_general:::plan
  Tp_of_Tc:::plan --> triangularUH
  conv:::plan --> conv_add:::plan & conv_smul:::plan & conv_sum:::plan & conv_nonneg:::plan
  conv_nonneg --> conv_peak_le:::plan
  triangle_volume --> conv_sum
```

Links to other modules: `Tc` (Time of concentration) feeds `Tp_of_Tc`; incremental runoff `ΔQᵢ`
(NRCS Step 6) is the rainfall excess `Pₑ,ₖ` fed into `conv`.
