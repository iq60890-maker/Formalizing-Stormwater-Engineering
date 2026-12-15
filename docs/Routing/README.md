# Reservoir and channel routing in plain English (planned)

Lean folder: `StormwaterLean/Routing/`. Sources: NEH 630 Ch. 17, TR-20 (storage-indication /
Modified Puls); Muskingum–Cunge. Status: not started. Lemma names are provisional.

## Planned intermediate results

| Planned lemma | Statement | Plain English |
|---|---|---|
| `continuity` | `(I₁+I₂)/2 − (O₁+O₂)/2 = (S₂−S₁)/Δt` | Discrete mass balance per time step |
| `indication` (def) | `ψ(O) = 2S(O)/Δt + O` | The storage-indication function |
| `indication_strictMono` | strictly increasing when storage and outflow increase with stage | Key hypothesis of the method |
| `step_exists_unique` | for each right-hand side there is exactly one `O₂` | Each routing step has one answer |
| `route_mass_balance` | `Σ inflow vol = Σ outflow vol + ΔS` over the whole storm | Water is conserved |
| `outflow_nonneg` | non-negative inflow gives non-negative outflow | No negative flow |
| `peak_attenuation` | `max O ≤ max I` | A pond never increases the peak |
| `peak_on_recession` | outflow peaks where it crosses the falling inflow limb | Classic level-pool property |
| `mc_coeffs` (def) | Muskingum `C₀, C₁, C₂` from `K, X, Δt` | Muskingum–Cunge coefficients |
| `mc_coeffs_sum_one` | `C₀ + C₁ + C₂ = 1` | Volume conservation |
| `mc_coeffs_nonneg` | non-negative under a stated `Δt` condition | When the method cannot produce negative flows |
| `mc_linear` | routing is linear in the inflow | Superposition holds |

## Planned network

```mermaid
graph TD
  classDef plan fill:#ffffff,stroke:#999,stroke-dasharray:4 3
  continuity:::plan --> indication:::plan --> indication_strictMono:::plan --> step_exists_unique:::plan
  step_exists_unique --> route_mass_balance:::plan
  step_exists_unique --> outflow_nonneg:::plan --> peak_attenuation:::plan --> peak_on_recession:::plan
  mc_coeffs:::plan --> mc_coeffs_sum_one:::plan & mc_coeffs_nonneg:::plan & mc_linear:::plan
```

Links to other modules: `storage` (Stage–storage) and the outlet curves (Weirs and orifices)
give `S(O)`; the unit hydrograph gives the inflow `I`.
