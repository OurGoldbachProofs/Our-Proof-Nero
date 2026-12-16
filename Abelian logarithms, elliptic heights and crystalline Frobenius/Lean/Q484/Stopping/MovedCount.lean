import Q484.Stopping.Minor
import Q484.Criterion.Average

namespace Q484.Stopping

open Finset
open scoped Classical

/-- L1244. The local input says that a surviving minor detects a mover
in the image of the common group at that prime. -/
theorem moved_prime_count {G : Type*} [Group G] [Fintype G]
    {X : ℕ → Type*} [∀ p, MulAction G (X p)] (W : ∀ p, X p)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hz : A.det ≠ 0)
    (b c : ℕ) (hc : n.factorial ≤ 2 ^ c)
    (h : ∀ i j, (A i j).natAbs ≤ 2 ^ b) (pool : Finset ℕ)
    (hp : ∀ p ∈ pool, Nat.Prime p) (hsize : c + b * n < pool.card)
    (hlocal : ∀ p ∈ pool, ((Int.castRingHom (ZMod p)).mapMatrix A).det ≠ 0 →
      ∃ g : G, g • W p ≠ W p) :
    ∃ t : Finset ℕ, t.Nonempty ∧ t ⊆ pool ∧ pool.card - (c + b * n) ≤ t.card ∧
      (∀ p ∈ t, ((Int.castRingHom (ZMod p)).mapMatrix A).det ≠ 0) ∧
      (∀ p ∈ t, (univ : Finset G).card ≤
        2 * (univ.filter (fun g : G => ¬ g • W p = W p)).card) := by
  let bad := fun p : ℕ => ((Int.castRingHom (ZMod p)).mapMatrix A).det = 0
  have hb := stopping_reduced_minor_count A hz b c hc h (pool.filter bad)
    (fun p hmem => hp p (mem_filter.mp hmem).1) (fun _ hmem => (mem_filter.mp hmem).2)
  have he := card_filter_add_card_filter_not (s := pool) bad
  refine ⟨pool.filter (fun p => ¬ bad p), card_pos.mp (by omega),
    filter_subset _ _, by omega, fun _ hmem => (mem_filter.mp hmem).2, ?_⟩
  intro p hmem
  obtain ⟨hpool, hgood⟩ := mem_filter.mp hmem
  rw [card_univ]
  exact Criterion.half_move (W p) (hlocal p hpool hgood)

/-- Scalar specialization for an integer witness bounded by 2^b. -/
theorem moved_scalar_count {G : Type*} [Group G] [Fintype G]
    {X : ℕ → Type*} [∀ p, MulAction G (X p)] (W : ∀ p, X p)
    (D : ℤ) (hz : D ≠ 0) (b : ℕ) (h : D.natAbs ≤ 2 ^ b)
    (pool : Finset ℕ) (hp : ∀ p ∈ pool, Nat.Prime p) (hsize : b < pool.card)
    (hlocal : ∀ p ∈ pool, (D : ZMod p) ≠ 0 → ∃ g : G, g • W p ≠ W p) :
    ∃ t : Finset ℕ, t.Nonempty ∧ t ⊆ pool ∧ pool.card - b ≤ t.card ∧
      (∀ p ∈ t, (D : ZMod p) ≠ 0) ∧
      (∀ p ∈ t, (univ : Finset G).card ≤
        2 * (univ.filter (fun g : G => ¬ g • W p = W p)).card) := by
  let A : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => D
  have ha : A.det = D := Matrix.det_fin_one A
  have hm : ∀ p : ℕ, ((Int.castRingHom (ZMod p)).mapMatrix A).det = (D : ZMod p) := by
    intro p
    rw [← RingHom.map_det, ha]
    rfl
  obtain ⟨t, ht, hsub, hcard, hgood, hmove⟩ := moved_prime_count W A
    (ha ▸ hz : A.det ≠ 0) b 0 (by decide) (fun _ _ => h) pool hp
    (by simpa using hsize) (fun p hmem hd => hlocal p hmem (by rwa [hm p] at hd))
  exact ⟨t, ht, hsub, by simpa using hcard,
    fun p hmem => by rw [← hm p]; exact hgood p hmem, hmove⟩

end Q484.Stopping
