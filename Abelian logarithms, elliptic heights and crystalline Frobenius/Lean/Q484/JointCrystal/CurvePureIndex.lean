import Q484.JointCrystal.CurvePureOpen
import Q484.Crystal.CentralizerBound

namespace Q484.JointCrystal
open Q484.Height Q484.Crystal
attribute [local instance] primeFact

variable {G : Type} [Group G]

theorem compactFiniteIndexOpen {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [TopologicalSpace G] [CompactSpace G]
    (r : G →* H) (hc : Continuous r) (hi : r.range.FiniteIndex) :
    IsOpen (Set.range r) := by
  let _ := hi
  exact r.range.isOpen_of_isClosed_of_finiteIndex (isCompact_range hc).isClosed

theorem sameDetOpen [TopologicalSpace G] [CompactSpace G]
    (t : G →* (∀ p : Nat.Primes, sameDet ℤ_[p.val]))
    (hc : Continuous t) (hi : t.range.FiniteIndex) : IsOpen (Set.range t) :=
  compactFiniteIndexOpen t hc hi

theorem cmCentralizer {K : Type} [Field K]
    (A B C : Mat2 K) (hn : ∀ t : K, A ≠ t • (1 : Mat2 K))
    (hb : A * B = B * A) (hc : A * C = C * A) :
    B * C = C * B := by
  obtain ⟨s,t,rfl⟩ := centralizer_span_two A B hn hb
  rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, one_mul, mul_one, hc]

theorem cmAdelicCommute (s : G →* (∀ p : Nat.Primes, (Mat2 ℤ_[p.val])ˣ))
    (A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val])
    (hn : ∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val]))
    (hc : ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (s g p).val =
      (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (s g p).val * A p) :
    ∀ g h, s g * s h = s h * s g := by
  intro g h
  funext p
  apply Units.ext
  change (s g p).val * (s h p).val = (s h p).val * (s g p).val
  have he := cmCentralizer (A p) _ _ (hn p) (hc p g) (hc p h)
  rw [← map_mul, ← map_mul] at he
  apply Matrix.ext
  intro i j
  apply IsFractionRing.injective ℤ_[p.val] ℚ_[p.val]
  exact congrArg (fun M : Mat2 ℚ_[p.val] => M i j) he

theorem curveImageOfIndex [TopologicalSpace G] [CompactSpace G]
    (r s : G →* (∀ p : Nat.Primes, (Mat2 ℤ_[p.val])ˣ))
    (image : (Continuous r ∧ r.range.FiniteIndex ∧
      ∃ A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
        (∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
        ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (s g p).val =
          (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (s g p).val * A p) ∨
      ∃ t : G →* (∀ p : Nat.Primes, sameDet ℤ_[p.val]),
        Continuous t ∧ t.range.FiniteIndex ∧ ∀ g p, (t g p).val = (r g p,s g p)) :
    (IsOpen (Set.range r) ∧ ∀ g h, s g * s h = s h * s g) ∨
      ∃ t : G →* (∀ p : Nat.Primes, sameDet ℤ_[p.val]),
        IsOpen (Set.range t) ∧ ∀ g p, (t g p).val = (r g p,s g p) := by
  rcases image with ⟨hr,hi,A,hn,hc⟩ | ⟨t,ht,hi,he⟩
  · exact Or.inl ⟨compactFiniteIndexOpen r hr hi, cmAdelicCommute s A hn hc⟩
  · exact Or.inr ⟨t,sameDetOpen t ht hi,he⟩

end Q484.JointCrystal

