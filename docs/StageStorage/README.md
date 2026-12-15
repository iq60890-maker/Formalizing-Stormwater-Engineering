# Stage–storage in plain English (planned)

Lean folder: `StormwaterLean/StageStorage/`. Status: not started. Lemma names are provisional.

## Planned intermediate results

| Planned lemma | Statement | Plain English |
|---|---|---|
| `area` (def) | plan area `A(h)` as a function of stage | Pond shape |
| `storage` (def) | `V(h) = ∫₀ʰ A(z) dz` | Storage is accumulated area |
| `storage_mono` | `A ≥ 0 → V` non-decreasing; strictly if `A > 0` | Higher water means more storage |
| `storage_deriv` | `dV/dh = A(h)` (fundamental theorem of calculus) | Each extra foot of stage adds the current area |
| `frustum_volume` | linear side slopes give `V = h/3 (A₁ + A₂ + √(A₁A₂))` | Conic (frustum) formula, proved exact |
| `avgEndArea_ge_frustum` | average-end-area `h(A₁+A₂)/2` ≥ frustum volume | The simple method never underestimates |
| `avgEndArea_error` | error = `h(√A₁ − √A₂)²/6` | How much it overestimates |
| `stage_of_storage_unique` | strictly increasing `V` has a unique inverse | Stage can be read from storage |

## Planned network

```mermaid
graph TD
  classDef plan fill:#ffffff,stroke:#999,stroke-dasharray:4 3
  area:::plan --> storage:::plan --> storage_mono:::plan & storage_deriv:::plan
  storage --> frustum_volume:::plan --> avgEndArea_ge_frustum:::plan
  frustum_volume --> avgEndArea_error:::plan --> avgEndArea_ge_frustum
  storage_mono --> stage_of_storage_unique:::plan
```
