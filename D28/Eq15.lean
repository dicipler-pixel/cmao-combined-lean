import D28.RawDiffPos  -- chained import: serialises the memory-heavy kernel checks under `lake build`

/-!
# D28 item 10(a) [N27]: BHL Eq. (1.5) reduced, `coeffₖ φ₀ = coeff_{2k+2} ψ` for `k ≤ 64`
(kernel `decide` on the list model of `DiracTimeD25.BhlBoundaryTest`; previously `k ≤ 23`)
-/

namespace D28

open PowerSeries DiracTimeD25.BHL

set_option maxRecDepth 100000 in
theorem rep_eq15_reduced_le64 :
    ∀ k < 65, (rep 65 phi0).getD k 0 = (rep 131 psi).getD (2 * k + 2) 0 := by
  rw [rep_phi0, rep_psi 131 11 (by norm_num)]
  decide +kernel

/-- Item 10(a) [N27]: `coeffₖ φ₀ = coeff_{2k+2} ψ` for `k ≤ 64`. -/
theorem eq15_reduced_le64 : ∀ k ≤ 64, coeff k phi0 = coeff (2 * k + 2) psi := by
  intro k hk
  have h := rep_eq15_reduced_le64 k (by omega)
  rwa [getD_rep_of_lt _ (by omega), getD_rep_of_lt _ (by omega)] at h

end D28
