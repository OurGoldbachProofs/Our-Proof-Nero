import Q473Plus.TatePairing

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge

variable {p : ℕ} [Fact p.Prime] {I J X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

noncomputable def tatePull (E : LayerCoordinates p I X) (F : LayerCoordinates p J Y)
    (f : X →+ Y) : (J → ℤ_[p]) →+ (I → ℤ_[p]) :=
  (Matrix.toLin' (tateMatrix E F f).transpose).toAddMonoidHom

theorem levelPair_dvd (E : LayerCoordinates p I X) (v : I → ℤ_[p])
    (h : ∀ x, levelPair E 1 (by decide) v x = 0) :
    ∃ w : I → ℤ_[p], v = p • w := by
  have d (i : I) : (p : ℤ_[p]) ∣ v i := by
    have hi := h ((E.coord 1 (by decide)).symm (Pi.single i 1))
    have hz : PadicInt.toZModPow 1 (v i) = 0 := by
      simpa [levelPair,Pi.single_apply] using hi
    rwa [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,pow_one] at hz
  choose w hw using d
  exact ⟨w,funext fun i => by rw [hw,Pi.smul_apply,nsmul_eq_mul]⟩

theorem tatePull_range (E : LayerCoordinates p I X) (F : LayerCoordinates p J Y)
    (f : X →+ Y) (u : Y →+ X) (uf : ∀ x, u (f x) = p • x)
    (fu : ∀ y, f (u y) = p • y) (v : I → ℤ_[p]) :
    v ∈ (tatePull E F f).range ↔
    ∀ x : killedBy X p 1, f x.val = 0 → levelPair E 1 (by decide) v x = 0 := by
  constructor
  · rintro ⟨w,rfl⟩ x hx
    change levelPair E 1 _ ((tateMatrix E F f).transpose.mulVec w) x = 0
    rw [transpose_pair,show mapKilled f p 1 x = 0 from Subtype.ext hx]
    simp [levelPair]
  · intro h
    have z (y : killedBy Y p 1) : levelPair F 1 (by decide) (tatePull F E u v) y = 0 := by
      change levelPair F 1 _ ((tateMatrix F E u).transpose.mulVec v) y = 0
      rw [transpose_pair]
      apply h
      change f (u y.val) = 0
      rw [fu]
      simpa using (show p^1 • y.val = 0 from y.property)
    obtain ⟨w,hw⟩ := levelPair_dvd F _ z
    refine ⟨w,?_⟩
    have he : tatePull E F f (tatePull F E u v) = p • v := tateMatrix_transpose F E u f uf v
    rw [hw,map_nsmul] at he
    funext i
    have hi := congrFun he i
    simp only [Pi.smul_apply,nsmul_eq_mul] at hi
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hi

end Q473Plus
