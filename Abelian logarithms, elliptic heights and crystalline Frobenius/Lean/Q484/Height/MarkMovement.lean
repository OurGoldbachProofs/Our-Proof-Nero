import Q484.Height.MarkInteger
import Q484.Height.TensorInteger
import Q484.Height.MarkPolynomial
import Q484.Stopping.ScalarMovement

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping Finset
open scoped Classical
variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

/-- The integral witness is fixed before the stopping space and the prime pool. -/
theorem mark_test_matrix (fst snd : J → I) (e n : ℤ) (hn : n ≠ 0)
    (k : ℕ) (b : MarkIndex I J → ℤ) :
    ∃ (A : Matrix (MarkWord I J k) (MarkWord I J k) ℤ) (M : ℕ),
      (∀ i j, |A i j| ≤ (M:ℤ)) ∧
      ∀ x, (A.map (Int.castRingHom ℂ)).mulVec x =
        (n:ℂ)^k • tensorAction k (markMatrix fst snd (e:ℂ) (n:ℂ)
          (fun i => ((b (.inl (i,0)) : ℂ), (b (.inl (i,1)) : ℂ)))
          (fun j => (b (.inr j) : ℂ))) x := by
  obtain ⟨B,hB⟩ := markMatrix_integer fst snd e n hn b
  obtain ⟨A,hA⟩ := tensor_integer k B _ n hB
  refine ⟨A,univ.sup (fun i => univ.sup (fun j => (A i j).natAbs)),?_,hA⟩
  intro i j
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr ((le_sup (f := fun j => (A i j).natAbs) (mem_univ j)).trans
    (le_sup (f := fun i => univ.sup (fun j => (A i j).natAbs)) (mem_univ i)))

theorem mark_move_group {κ : Type} [Fintype κ]
    (F : Set (κ → ℤ)) (A : Matrix κ κ ℤ)
    (T : (κ → ℂ) →L[ℂ] (κ → ℂ)) (c : ℂ) (hc : c ≠ 0)
    (he : ∀ x, (A.map (Int.castRingHom ℂ)).mulVec x = c • T x)
    (hm : ∃ x ∈ equationSpace ℂ F, T x ∉ equationSpace ℂ F)
    (R M b : ℕ) (hR : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R)
    (hA : ∀ i j, |A i j| ≤ (M : ℤ))
    (hsize : ∀ n m : ℕ, n + m = Fintype.card κ →
      Fintype.card κ * (R * (Fintype.card κ * (M * (n.factorial * R ^ n * m)))) ≤ 2 ^ b)
    (pool : Finset ℕ) (hp : ∀ p ∈ pool, p.Prime) (hb : 2 * b ≤ pool.card)
    (hne : pool.Nonempty)
    {G : Type*} [Group G] [Fintype G] {X : ℕ → Type*} [∀ p, MulAction G (X p)]
    (W : ∀ p, X p)
    (hlocal : ∀ p ∈ pool, (∃ x ∈ reducedEquationLattice p F,
        (A.map (Int.castRingHom (ZMod p))).mulVec x ∉ reducedEquationLattice p F) →
        ∃ g : G, g • W p ≠ W p) :
    ∃ t : Finset ℕ, t.Nonempty ∧ t ⊆ pool ∧ pool.card ≤ 2 * t.card ∧
      (∀ p ∈ t, (univ : Finset G).card ≤
        2 * (univ.filter (fun g : G => ¬ g • W p = W p)).card) := by
  let L := (A.map (Int.castRingHom ℂ)).mulVecLin
  have hl : ∀ v : κ → ℤ, L (fun i => (v i : ℂ)) = fun i => (A.mulVec v i : ℂ) := by
    intro v
    funext i
    change ((A.map (Int.castRingHom ℂ)).mulVec (fun j => (v j : ℂ))) i = _
    simp [Matrix.mulVec, dotProduct]
  have hmove : ∃ x ∈ equationSpace ℂ F, L x ∉ equationSpace ℂ F := by
    obtain ⟨x,hx,hout⟩ := hm
    refine ⟨x,hx,fun h => hout ?_⟩
    change (A.map (Int.castRingHom ℂ)).mulVec x ∈ equationSpace ℂ F at h
    rw [he] at h
    simpa only [inv_smul_smul₀ hc] using (equationSpace ℂ F).smul_mem c⁻¹ h
  obtain ⟨t,ht,hs,hcard,_,hcount⟩ := scalarMovement_group F A L hl hmove R M b
    hR hA hsize pool hp hb hne W hlocal
  exact ⟨t,ht,hs,hcard,hcount⟩

end Q484.Height
