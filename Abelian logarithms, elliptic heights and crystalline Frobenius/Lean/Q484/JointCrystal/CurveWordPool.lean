import Q484.JointCrystal.CurveWord

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Upper
variable {I J G : Type} [Group G] [Fintype (Col I J)] [DecidableEq (Col I J)]
  {k N : ℕ}

theorem curve_word_pool (i j : J → I) (e : ℤ) (F : Set (FrameWord I J k → ℤ))
    (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime]
    (hd : ∀ p : ↥pool, p.val ∣ N) (ρ : G →* CoordinateAut (Col I J) N) (T : ℕ)
    (majority : ∃ U ⊆ pool, T < U.card ∧ ∀ p : ↥pool, p.val ∈ U →
      ∀ g : G, ∀ x ∈ equationSpace (ZMod p.val) F,
      reduceRepresentation (hd p) (wordRepresentation k ρ) g x ∈ equationSpace (ZMod p.val) F)
    (n : ℤ)
    (marks : ∀ p : ↥pool, (n : ZMod p.val) ≠ 0 ∧ ∀ u c, ∃ g : G, ∀ x,
      reduceRepresentation (hd p) (wordRepresentation k ρ) g x =
        modTensor p.val (markFieldMatrix i j (e : ZMod p.val) (n : ZMod p.val) u c) x)
    (cols : ∀ p : ↥pool, ∀ A : Matrix (Fin 2) (Fin 2) (ZMod p.val), A.det = 1 → ∃ g : G,
      let M := LinearMap.toMatrix' (reduceRepresentation (hd p) ρ g).toLinearMap
      M .scalar .scalar = 1 ∧
      (∀ r s, pureColumn s → s ≠ .scalar → M r s = pureColMatrix A r s) ∧
      (∀ r, pureColumn r → M r .scalar = pureColMatrix A r .scalar)) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ T < S.card ∧ curveTests i j e k F S := by
  obtain ⟨S,hsub,hcard,hstable⟩ := majority
  refine ⟨S,?_,hcard,?_⟩
  · intro p hp
    exact (inferInstance : Fact (⟨p,hsub hp⟩ : ↥pool).val.Prime).out
  intro p hp inst
  let q : ↥pool := ⟨p,hsub hp⟩
  exact curve_word i j e F (hd q) ρ (hstable q hp) n (marks q).1 (marks q).2 (cols q)

end Q484.JointCrystal
