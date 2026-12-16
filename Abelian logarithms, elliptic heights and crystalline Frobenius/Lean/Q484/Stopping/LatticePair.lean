import Mathlib

namespace Q484.Stopping

variable {κ : Type*} [Fintype κ] {N : ℕ} [NeZero N]
    (S : AddSubgroup (κ → ZMod N))

/-- The restriction of a lattice frequency to the sampling subgroup. -/
noncomputable def latticePair (f : Multiplicative (κ → ZMod N)) :
    Multiplicative S →* ℂˣ where
  toFun g := Circle.toUnits (ZMod.toCircle (∑ i, f.toAdd i * g.toAdd.val i))
  map_one' := by
    change Circle.toUnits (ZMod.toCircle (∑ i, f.toAdd i * (0 : ZMod N))) = 1
    simp [AddChar.map_zero_eq_one]
  map_mul' g h := by
    change Circle.toUnits (ZMod.toCircle (∑ i, f.toAdd i *
      (g.toAdd.val i + h.toAdd.val i))) = _
    simp only [mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul, map_mul]

theorem latticePair_apply (f : Multiplicative (κ → ZMod N)) (g : Multiplicative S) :
    (latticePair S f g : ℂ) = ZMod.stdAddChar (∑ i, f.toAdd i * g.toAdd.val i) := rfl

theorem latticePair_mul (a b : Multiplicative (κ → ZMod N)) (g : Multiplicative S) :
    latticePair S (a * b) g = latticePair S a g * latticePair S b g := by
  apply Units.ext
  rw [Units.val_mul, latticePair_apply, latticePair_apply, latticePair_apply]
  change ZMod.stdAddChar (∑ i, (a.toAdd i + b.toAdd i) * g.toAdd.val i) = _
  simp only [add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

theorem latticePair_sep (g : Multiplicative S) (hg : g ≠ 1) :
    ∃ f, latticePair S f g ≠ 1 := by
  classical
  by_contra! h
  apply hg
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext i
  let f := Multiplicative.ofAdd (fun j : κ => if j = i then (1 : ZMod N) else 0)
  have e := congrArg (fun u : ℂˣ => (u : ℂ)) (h f)
  change ZMod.stdAddChar (∑ j, (if j = i then (1 : ZMod N) else 0) *
    g.toAdd.val j) = 1 at e
  change g.toAdd.val i = 0
  apply ZMod.injective_stdAddChar
  simpa [ite_mul, AddChar.map_zero_eq_one] using e

theorem latticePair_eq_iff (f g : Multiplicative (κ → ZMod N)) (d : κ → ℤ)
    (hd : ∀ i, (d i : ZMod N) = f.toAdd i - g.toAdd i) :
    latticePair S f = latticePair S g ↔
      ∀ v : κ → ℤ, (fun i => (v i : ZMod N)) ∈ S → (N : ℤ) ∣ ∑ i, d i * v i := by
  have test (t : Multiplicative S) (v : κ → ℤ)
      (hv : ∀ i, (v i : ZMod N) = t.toAdd.val i) :
      latticePair S f t = latticePair S g t ↔ (N : ℤ) ∣ ∑ i, d i * v i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Units.ext_iff,
      latticePair_apply, latticePair_apply, ZMod.injective_stdAddChar.eq_iff]
    simp only [Int.cast_sum, Int.cast_mul, hd, hv, sub_mul, Finset.sum_sub_distrib,
      sub_eq_zero]
  constructor
  · intro e v hv
    exact (test (Multiplicative.ofAdd (⟨_, hv⟩ : S)) v (fun _ => rfl)).mp
      (DFunLike.congr_fun e _)
  intro h
  apply MonoidHom.ext
  intro t
  let v : κ → ℤ := fun i => (t.toAdd.val i).val
  have hv : ∀ i, (v i : ZMod N) = t.toAdd.val i := by
    intro i
    simp [v]
  apply (test t v hv).mpr
  apply h
  rw [show (fun i => (v i : ZMod N)) = t.toAdd.val from funext hv]
  exact t.toAdd.property

end Q484.Stopping


