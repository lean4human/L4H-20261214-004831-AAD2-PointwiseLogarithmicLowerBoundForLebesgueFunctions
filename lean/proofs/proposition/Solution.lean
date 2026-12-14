import Target
import Erdos1132.Additive.Main

/- The supporting Erdos1132 modules adapt the anonymous Lean archive for
Sharp pointwise bounds for Lebesgue functions, https://doi.org/10.5281/zenodo.22646508,
under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.
Adaptations update the Mathlib APIs and retain only the dependencies of Theorem 1(i).
The proof below transfers the additive bound to the frozen proposition. -/

open scoped BigOperators

private theorem lebesgueProduct_eq {n : ℕ} (X : Erdos1132.Nodes n) (x : ℝ) :
    (∑ i : Fin n, |∏ j ∈ Finset.univ.erase i, (x - X.point j) / (X.point i - X.point j)|) =
      X.lebesgue x := by
  simp only [Erdos1132.Nodes.lebesgue, Erdos1132.Nodes.cardinal, Lagrange.basis,
    Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, div_eq_mul_inv, mul_comm]

theorem wishpool_solution : wishpool_target_prop := by
  intro X hinj hI
  let rows : ∀ n, Erdos1132.Nodes n := fun n => ⟨X n, hinj n, hI n⟩
  let zeroInterior : Set.Ioo (-1 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  letI : Nonempty (Set.Ioo (-1 : ℝ) 1) := ⟨zeroInterior⟩
  obtain ⟨x, C, hC⟩ := (Erdos1132.dense_additive_lower_bound rows).nonempty
  refine ⟨x, x.property, C, ?_⟩
  intro N
  obtain ⟨n, hn, h⟩ := Filter.frequently_atTop.mp hC N
  exact ⟨n, hn, by simpa only [← lebesgueProduct_eq] using h⟩
