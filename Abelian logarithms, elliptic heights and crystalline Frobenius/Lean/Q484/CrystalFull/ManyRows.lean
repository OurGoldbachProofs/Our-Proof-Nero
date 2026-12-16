import Q484.CrystalFull.ManyCost
import Q484.CrystalFull.ManyStage
import Q484.JointCrystal.CurveStablePool

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal Q484.Stopping
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

theorem reduction_from_rows {h : ℕ} (F : Set (Words σ h → ℤ)) (b c T : ℕ)
    (hc : Fintype.card (Words σ h) ≤ 2 ^ c)
    (hf : ∀ f ∈ F, ∀ i, |f i| ≤ (2 : ℤ) ^ b)
    (tests : Finset (Fin 5 → ℤ)) (P : Nat.Primes → Prop)
    (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (good : ∀ p, ∀ h : p ∈ S, P ⟨p,hp p h⟩)
    (stable : ∀ p, ∀ hr : p ∈ S, letI : Fact p.Prime := ⟨hp p hr⟩;
      ∀ g : L ≃ₐ[K] L,
      ∀ y ∈ equationSpace (ZMod p) F, leftTate d ⟨p,hp p hr⟩ g y ∈ equationSpace (ZMod p) F)
    (cost : testMass σ h tests * (2^b * 2^((c+b)*Fintype.card (Words σ h)+1)) ≤ 2^T)
    (many : (c+b)*Fintype.card (Words σ h) + T < S.card) :
    Nonempty (ReductionWindow d P h (equationSpace ℂ F) tests) := by
  let A : Matrix F (Words σ h) ℤ := Matrix.of fun f i => f.val i
  obtain ⟨m,v,hm,mb,hv,span⟩ := matrix_intersection_size A b c hc
    (fun f i => hf _ f.property i)
  obtain ⟨U,sub,hU,avoid⟩ := primes_avoiding_minor S hp m hm _ T mb many
  have eq (R : Type) [Field R] (hr : (m : R) ≠ 0) :
      equationSpace R F = Submodule.span R (Set.range (fun j i => (v j i : R))) := by
    ext y
    rw [equationSpace_iff,span R hr]
    exact ⟨fun h f => h _ f.property,fun h f he => h ⟨f,he⟩⟩
  refine ⟨{
    J := Words σ h
    D := F
    v := v
    a := fun f => f.val
    gen := eq ℂ (by exact_mod_cast hm)
    eqs := ?_
    S := U
    prime := fun p hu => hp p (sub hu)
    good := fun p hu => good p (sub hu)
    stable := ?_
    small := ?_
  }⟩
  · intro y
    rw [equationSpace_iff]
    exact ⟨fun h f => h _ f.property,fun h f hf => h ⟨f,hf⟩⟩
  · intro p hu g j
    letI : Fact p.Prime := ⟨hp p (sub hu)⟩
    have he := eq (ZMod p) (avoid p hu).2
    rw [← he]
    apply stable p (sub hu) g
    rw [he]
    exact Submodule.subset_span ⟨j,rfl⟩
  · intro s z hz t j
    have lt : (2 : ℤ)^T < 2^U.card := pow_lt_pow_right₀ (by decide) hU
    exact small_of_heights tests U.card t.val (v j) _ _ (hf _ t.property) (hv j)
      (by positivity) (by positivity) (cost.trans_lt lt) s z hz

end
end Q484.CrystalFull


