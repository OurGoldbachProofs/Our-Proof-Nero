import Q484.Curve.CanonicalOrders

namespace Q484.Curve
open Module
noncomputable section
variable {k X U : Type*} [Field k] [AddCommGroup U] [Module k U]
  (G : Submodule k (PowerSeries k)) (jet : X → G →ₗ[k] PowerSeries k)
  {H : Submodule k (PowerSeries k)} (E : G ≃ₗ[k] H)

def stollRebasedJet (x : X) : H →ₗ[k] PowerSeries k :=
  (jet x).comp E.symm.toLinearMap

@[simp] theorem stollRebasedJet_apply (x : X) (w : G) :
    stollRebasedJet G jet E x (E w) = jet x w := by
  change jet x (E.symm (E w)) = _
  rw [E.symm_apply_apply]

theorem stollRebaseMinus_mem (D : X → ℕ) (w : G) :
    (E w).val ∈ canonicalMinus H (stollRebasedJet G jet E) D ↔
      w.val ∈ canonicalMinus G jet D := by
  constructor
  · rintro ⟨_,h⟩
    refine ⟨w.property,fun x i hi => ?_⟩
    change PowerSeries.coeff i (jet x w) = 0
    rw [← stollRebasedJet_apply G jet E x w]
    exact h x i hi
  · rintro ⟨_,h⟩
    refine ⟨(E w).property,fun x i hi => ?_⟩
    change PowerSeries.coeff i (stollRebasedJet G jet E x (E w)) = 0
    rw [stollRebasedJet_apply]
    exact h x i hi

def stollRebaseMinusEquiv (D : X → ℕ) :
    canonicalMinus G jet D ≃ₗ[k] canonicalMinus H (stollRebasedJet G jet E) D where
  toFun w := ⟨(E ⟨w.val,Exists.choose w.property⟩).val,
    (stollRebaseMinus_mem G jet E D ⟨w.val,Exists.choose w.property⟩).mpr w.property⟩
  invFun v := by
    let w : H := ⟨v.val,Exists.choose v.property⟩
    refine ⟨(E.symm w).val,(stollRebaseMinus_mem G jet E D (E.symm w)).mp ?_⟩
    rw [E.apply_symm_apply]
    exact v.property
  left_inv w := by
    apply Subtype.ext
    exact congrArg (fun t : G => t.val) (E.symm_apply_apply ⟨w.val,Exists.choose w.property⟩)
  right_inv v := by
    apply Subtype.ext
    exact congrArg (fun t : H => t.val) (E.apply_symm_apply ⟨v.val,Exists.choose v.property⟩)
  map_add' w v := by
    apply Subtype.ext
    exact congrArg (fun t : H => t.val) (map_add E ⟨w.val,Exists.choose w.property⟩ ⟨v.val,Exists.choose v.property⟩)
  map_smul' r w := by
    apply Subtype.ext
    exact congrArg (fun t : H => t.val) (map_smul E r ⟨w.val,Exists.choose w.property⟩)

theorem stollRebase [Infinite X] (faithful : ∀ x, Function.Injective (jet x))
    (finiteZeros : ∀ w : G, w ≠ 0 → {x | PowerSeries.coeff 0 (jet x w) = 0}.Finite)
    (pull : U →ₗ[k] G) (inj : Function.Injective pull) (u : U) (hu : u ≠ 0) :
    ∃ o : X, let E := LinearEquiv.ofInjective (jet o) (faithful o)
             (∀ w, stollRebasedJet G jet E o w = w.val) ∧
             PowerSeries.coeff 0 (E (pull u)).val ≠ 0 ∧
             finrank k G = finrank k (jet o).range ∧
             ∀ D, finrank k (canonicalMinus G jet D) =
               finrank k (canonicalMinus (jet o).range (stollRebasedJet G jet E) D) := by
  classical
  have h := finiteZeros (pull u) (fun e => hu (inj (e.trans (map_zero pull).symm)))
  obtain ⟨o,ho⟩ := Infinite.exists_notMem_finset h.toFinset
  let e := LinearEquiv.ofInjective (jet o) (faithful o)
  refine ⟨o,?_,?_,e.finrank_eq,fun D => (stollRebaseMinusEquiv G jet e D).finrank_eq⟩
  · intro w
    obtain ⟨v,rfl⟩ := e.surjective w
    exact stollRebasedJet_apply G jet e o v
  · exact fun hz => ho (h.mem_toFinset.mpr hz)

end
end Q484.Curve


