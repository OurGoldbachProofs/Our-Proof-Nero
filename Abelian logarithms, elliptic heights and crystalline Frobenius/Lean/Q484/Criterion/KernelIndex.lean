import Q484.Criterion.Codimension
import Q484.Stopping.CRT
import Q484.Tensor.Tests

namespace Q484.Criterion

open Module

variable {G : Type*} [AddCommGroup G]

/-- Project the actual local quotient to precisely the required number
of coordinates, allowing reduction of the rational space to lose rank. -/
theorem local_kernel_projection {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (r : G →+ V) (hr : Function.Surjective r)
    (S T : AddSubgroup G) (U W : Submodule K V) (w d : ℕ)
    (hS : ∀ x ∈ S, r x ∈ U) (hT : ∀ x ∈ T, r x ∈ W)
    (hu : w ≤ finrank K (V ⧸ U)) (hw : finrank K W ≤ d) :
    ∃ f : G →+ (Fin (w - d) → K), Function.Surjective f ∧ S ⊔ T ≤ f.ker := by
  classical
  let e := (finBasis K (V ⧸ (U ⊔ W))).equivFun
  let i := Fin.castLE (codimension_after_sum U W w d hu hw)
  let π : (Fin (finrank K (V ⧸ (U ⊔ W))) → K) →+ (Fin (w - d) → K) :=
    { toFun := fun x j => x (i j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hi : Function.Injective i := by
    intro a b h
    have hv := congrArg Fin.val h
    exact Fin.ext hv
  have hp : Function.Surjective π := by
    intro y
    refine ⟨Function.extend i y 0, ?_⟩
    funext j
    exact hi.extend_apply y 0 j
  let q := (U ⊔ W).mkQ
  let f := π.comp (e.toLinearMap.toAddMonoidHom.comp (q.toAddMonoidHom.comp r))
  refine ⟨f, hp.comp (e.surjective.comp ((U ⊔ W).mkQ_surjective.comp hr)), ?_⟩
  have aux (x : G) (hx : r x ∈ U ⊔ W) : x ∈ f.ker := by
    change π (e (q (r x))) = 0
    have hz : q (r x) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr hx
    rw [hz, map_zero, map_zero]
  exact sup_le (fun x hx => aux x ((show U ≤ U ⊔ W from le_sup_left) (hS x hx)))
    (fun x hx => aux x ((show W ≤ U ⊔ W from le_sup_right) (hT x hx)))

/-- Lines 1257–1260, with T the image of the integral lattice modulo N. -/
theorem kernel_index_bound [Finite G] (S T : AddSubgroup G) (s : Finset ℕ)
    (w d : ℕ) (hs : ∀ l ∈ s, Nat.Prime l)
    (h : ∀ l ∈ s, ∃ f : G →+ (Fin (w - d) → ZMod l),
      Function.Surjective f ∧ S ⊔ T ≤ f.ker) :
    (∏ l ∈ s, l) ^ (w - d) ≤ (S ⊔ T).index := by
  classical
  choose! f hf hk using h
  have eq := Q484.Stopping.crt_many s (w - d) (fun l => (f l).ker) hs (by
    intro l hl
    have : NeZero l := ⟨(hs l hl).ne_zero⟩
    rw [AddSubgroup.index_ker, (f l).range_eq_top_of_surjective (hf l hl),
      AddSubgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, ZMod.card])
  rw [← eq]
  exact Nat.le_of_dvd AddSubgroup.index_pos (AddSubgroup.index_dvd_of_le
    (Finset.le_inf fun l hl => hk l hl))

theorem kernel_test_budget [Finite G] (S T : AddSubgroup G) (s : Finset ℕ)
    (w d : ℕ) (hs : ∀ l ∈ s, Nat.Prime l)
    (h : ∀ l ∈ s, ∃ f : G →+ (Fin (w - d) → ZMod l),
      Function.Surjective f ∧ S ⊔ T ≤ f.ker)
    {b k : ℕ} (hb : 0 < b) (hk : 0 < k) (hd : d ≤ b)
    (x : Fin d → Fin b → ℤ) (hx : ∀ i, x i ≠ 0)
    {B D : ℝ} (hB : 0 < B) (hmax : ∀ i, ‖x i‖ ≤ B) (hD : 1 ≤ D)
    (hscale : D ≤ (((∏ l ∈ s, l) ^ (w - d) : ℕ) : ℝ))
    (hlog : Real.log B ≤ 1 / (4 * (b : ℝ)) * Real.log D) :
    D ^ ((1 : ℝ) / 2 + 2 * (1 / (100 * (b : ℝ) * k)) * k * d) *
      (∏ i, ‖x i‖) ≤ ((S ⊔ T).index : ℝ) := by
  refine Q484.Tensor.test_product_budget hb hk hd x hx hB hmax hD ?_ hlog
  exact hscale.trans (by exact_mod_cast kernel_index_bound S T s w d hs h)

end Q484.Criterion
