import Q484.Height.MarkMovement
import Q484.Height.MovementBits
import Q484.Height.StageSym

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping Finset
open scoped Classical
variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

/-- For a fixed integral test, only the bit size of the defining forms varies.
A realized action on the reduced integral lattice supplies the local mover. -/
theorem marked_test_count (fst snd : J → I) (e n : ℤ) (hn : n ≠ 0)
    (k : ℕ) (b : MarkIndex I J → ℤ) :
    let T := tensorAction k (markMatrix fst snd (e:ℂ) (n:ℂ)
      (fun i => ((b (.inl (i,0)) : ℂ), (b (.inl (i,1)) : ℂ)))
      (fun j => (b (.inr j) : ℂ)))
    let d := Fintype.card (MarkWord I J k)
    ∃ (A : Matrix (MarkWord I J k) (MarkWord I J k) ℤ) (q : ℕ),
      (∀ x, (A.map (Int.castRingHom ℂ)).mulVec x = (n:ℂ)^k • T x) ∧
      ∀ (w : Col I J → ℂ) (H : ℕ → ℤ) (ε : ℕ → ℝ) (j r : ℕ),
      (∀ i < j, H i ≤ (2:ℤ)^r) →
      let F := stageForms (symmetryForms (Col I J) k) (pureCoordinates k w) H ε j
      ∀ (pool : Finset ℕ), (∀ p ∈ pool, p.Prime) →
        2 * (q + r*(d+1)) ≤ pool.card → pool.Nonempty →
      ∀ {G : Type} [Group G] [Fintype G] {X : ℕ → Type} [∀ p, MulAction G (X p)]
        (W : ∀ p, X p)
        (space : ∀ p, X p → Submodule (ZMod p) (MarkWord I J k → ZMod p)),
        (∀ p ∈ pool, space p (W p) = reducedEquationLattice p F) →
        (∀ p ∈ pool, ∃ g : G, ∀ x ∈ reducedEquationLattice p F,
          (A.map (Int.castRingHom (ZMod p))).mulVec x ∈ space p (g • W p)) →
        (∃ x ∈ equationSpace ℂ F, T x ∉ equationSpace ℂ F) →
        ∃ t : Finset ℕ, t.Nonempty ∧ t ⊆ pool ∧ pool.card ≤ 2 * t.card ∧
          ∀ p ∈ t, (univ : Finset G).card ≤
            2 * (univ.filter (fun g : G => ¬ g • W p = W p)).card := by
  intro T d
  obtain ⟨A,M,hA,he⟩ := mark_test_matrix fst snd e n hn k b
  obtain ⟨q,hq⟩ := movement_bits d M
  refine ⟨A,q,he,?_⟩
  intro w H ε j r hH F pool hp hsize hne G _ _ X _ W space hW hact hm
  have hc : (n:ℂ)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn)
  have hR := pure_stage_hb k w H ε j (2^r) (one_le_pow₀ (by decide))
    (fun i hi => by simpa using hH i hi)
  refine mark_move_group F A T _ hc he hm _ M _ hR hA (hq r) pool hp hsize hne W ?_
  intro p hpool hmove
  obtain ⟨x,hx,hout⟩ := hmove
  obtain ⟨g,hg⟩ := hact p hpool
  refine ⟨g,fun h => hout ?_⟩
  have hh := hg x hx
  rwa [h,hW p hpool] at hh

end Q484.Height
