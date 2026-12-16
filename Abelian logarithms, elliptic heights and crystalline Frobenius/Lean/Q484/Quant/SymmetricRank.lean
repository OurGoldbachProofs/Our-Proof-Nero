import Q484.Main.StopSpace

namespace Q484.Quant
open Q484.Main Q484.Stopping Module

theorem symmetric_rank_bound (K σ : Type) [Field K] [Fintype σ] [DecidableEq σ] (k : ℕ) :
    finrank K (equationSpace K (symmetryForms σ k)) ≤
      Nat.choose (Fintype.card σ + k - 1) k := by
  classical
  let key : (Fin k → σ) → Sym σ k := fun x =>
    ⟨(Finset.univ : Finset (Fin k)).val.map x, by simp⟩
  have fiber (x : Fin k → σ) (a : σ) :
      Fintype.card {i // x i = a} =
        ((key x).val.filter (fun b => b = a)).card := by
    rw [Fintype.card_subtype]
    change _ = (((Finset.univ : Finset (Fin k)).val.map x).filter (fun b => b = a)).card
    rw [Multiset.filter_map, Multiset.card_map]
    rfl
  let pull : (Sym σ k → K) →ₗ[K] ((Fin k → σ) → K) :=
    { toFun := fun f => f ∘ key
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have sub : equationSpace K (symmetryForms σ k) ≤ LinearMap.range pull := by
    intro v hv
    have he (x y : Fin k → σ) (hxy : key x = key y) : v x = v y := by
      let e (a : σ) : {i // x i = a} ≃ {i // y i = a} :=
        Fintype.equivOfCardEq (by rw [fiber x a, fiber y a, hxy])
      have hcomp : y ∘ Equiv.ofFiberEquiv e = x :=
        funext (Equiv.ofFiberEquiv_map e)
      have h := (equationSpace_iff _ _ _).mp hv _
        (show Pi.single y 1 - Pi.single (y ∘ Equiv.ofFiberEquiv e) 1 ∈ symmetryForms σ k
          from ⟨y, Equiv.ofFiberEquiv e, rfl⟩)
      rw [equality_form, hcomp, sub_eq_zero] at h
      exact h.symm
    refine ⟨fun s => if h : ∃ y, key y = s then v h.choose else 0, ?_⟩
    funext x
    change (if h : ∃ y, key y = key x then v h.choose else 0) = v x
    have hx : ∃ y, key y = key x := ⟨x,rfl⟩
    rw [dif_pos hx]
    exact he _ _ hx.choose_spec
  refine (Submodule.finrank_mono sub).trans ((LinearMap.finrank_range_le pull).trans ?_)
  rw [Module.finrank_pi, Sym.card_sym_eq_choose]

theorem symmetric_rank (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    finrank ℂ (equationSpace ℂ (symmetryForms (Letter ι) k)) ≤
      Nat.choose (1 + Fintype.card ι + Fintype.card ι ^ 2 + k - 1) k := by
  simpa [Letter, pow_two, add_assoc] using symmetric_rank_bound ℂ (Letter ι) k

end Q484.Quant
