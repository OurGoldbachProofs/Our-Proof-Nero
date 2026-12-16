import Mathlib

open Order TopologicalSpace Topology
namespace Q484.Local

theorem properClosedDimension {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    {Z : Set X} (hc : IsClosed Z) (hp : Z ≠ Set.univ)
    {g : ℕ} (hg : 0 < g) (hd : topologicalKrullDim X ≤ (g : WithBot ℕ∞)) :
    topologicalKrullDim Z ≤ ((g - 1 : ℕ) : WithBot ℕ∞) := by
  let T : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hm := IrreducibleCloseds.map_strictMono_of_isInducing
    (show IsInducing (Subtype.val : Z → X) from IsInducing.subtypeVal)
  rw [topologicalKrullDim, krullDim_eq_iSup_height]
  refine iSup_le fun W => ?_
  have hlt : IrreducibleCloseds.map (Subtype.val : Z → X) continuous_subtype_val W < T := by
    refine lt_of_le_not_ge (fun _ _ => Set.mem_univ _) ?_
    intro he
    apply hp
    refine Set.eq_univ_of_forall fun x => ?_
    have hs : (Subtype.val : Z → X) '' (W : Set Z) ⊆ Z := by
      rintro _ ⟨y, _, rfl⟩
      exact y.property
    exact closure_minimal hs hc (he (show x ∈ T from Set.mem_univ _))
  have h : height W + 1 ≤ height T :=
    (add_le_add (height_le_height_apply_of_strictMono _ hm W) le_rfl).trans
      (height_add_one_le hlt)
  have ht : (height T : WithBot ℕ∞) ≤ (g : WithBot ℕ∞) :=
    (height_le_krullDim T).trans hd
  have htg : height T ≤ (g : ℕ∞) := by exact_mod_cast ht
  have hn := h.trans htg
  suffices height W ≤ ((g-1 : ℕ) : ℕ∞) by exact WithBot.coe_le_coe.mpr this
  generalize height W = n at hn ⊢
  induction n using ENat.recTopCoe with
  | top => simp at hn
  | coe n =>
    have hng : n + 1 ≤ g := by exact_mod_cast hn
    exact_mod_cast (show n ≤ g - 1 by omega)

end Q484.Local
