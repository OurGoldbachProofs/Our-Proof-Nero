import Q484.Tensor.CompressedCost
import Q484.Smooth.OrbitLetter

namespace Q484.Upper
open Q484.Smooth hiding digitCost
open Q484.Tensor

variable {G Ξ T X K : Type} [Field K] [Fintype X]

private theorem charge_sum (w : List Ξ) (f : Ξ → ℕ) (r : ℕ)
    (h : ∀ a ∈ w, f a ≤ r) : (w.map f).sum ≤ w.length * r := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (w.length * r)]
    exact Nat.add_le_add (h a (by simp)) (ih fun l hl => h l (List.mem_cons_of_mem _ hl))

/-- The two charges correspond to the localized letter correction
and the boundary cost of the coordinate stream. -/
theorem orbitCharge (w : List Ξ) (E : Ξ → Matrix X X ℂ) (cost : Ξ → ℕ)
    (gap n r c : ℕ) (hn : w.length ≤ n)
    (hr : ∀ a ∈ w, (E a).rank ≤ r) (hc : ∀ a ∈ w, cost a ≤ c) :
    digitCost gap (fun _ : Unit => w) E cost () ≤
      if w.isEmpty then gap else n * (r + c) := by
  have h := Nat.add_le_add (charge_sum w (fun a => (E a).rank) r hr)
    (charge_sum w cost c hc)
  rw [← Nat.mul_add] at h
  cases w with
  | nil => simp [digitCost]
  | cons a w =>
    simpa [digitCost] using h.trans (Nat.mul_le_mul_right (r+c) hn)

theorem orbitChargeFamily (bad : Finset G) (window : T → ℤ → Prop)
    (digits : T → ℤ → List Ξ) (E : G → Ξ → Matrix X X ℂ) (cost : G → Ξ → ℕ)
    (gap n : ℕ) (r c : ↥bad → ℕ)
    (hn : ∀ t u, window t u → (digits t u).length ≤ n)
    (hr : ∀ g : ↥bad, ∀ t u, window t u → ∀ a ∈ digits t u, (E g.val a).rank ≤ r g)
    (hc : ∀ g : ↥bad, ∀ t u, window t u → ∀ a ∈ digits t u, cost g.val a ≤ c g) :
    ∀ g : ↥bad, ∀ t u, window t u →
      digitCost gap (fun _ : Unit => digits t u) (E g.val) (cost g.val) () ≤
        max gap (n * (r g + c g)) := by
  intro g t u hu
  refine (orbitCharge (digits t u) (E g.val) (cost g.val) gap n (r g) (c g)
    (hn t u hu) (hr g t u hu) (hc g t u hu)).trans ?_
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The explicit expansion from gridStream has positive length even
when the represented integer is zero. -/
theorem orbitChargeDigits {k m : ℕ} (hk : 0 < k)
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (bad : Finset G) (window : T → ℤ → Prop) (digits : T → ℤ → List Ξ)
    (E : G → Ξ → Matrix X X ℂ) (cost : G → Ξ → ℕ)
    (gap : ℕ) (r c : ↥bad → ℕ)
    (hd : ∀ t u, window t u → ∃ d : Fin k → ℤ,
      digits t u = (digitLetters m d).map (encode t))
    (hr : ∀ g : ↥bad, ∀ t u, window t u → ∀ a ∈ digits t u, (E g.val a).rank ≤ r g)
    (hc : ∀ g : ↥bad, ∀ t u, window t u → ∀ a ∈ digits t u, cost g.val a ≤ c g) :
    ∀ g : ↥bad, ∀ t u, window t u →
      digitCost gap (fun _ : Unit => digits t u) (E g.val) (cost g.val) () ≤
        k * (3 * 2^k) * (r g + c g) := by
  intro g t u hu
  obtain ⟨d, he⟩ := hd t u hu
  have len : (digits t u).length = k * (3 * 2^k) := by
    rw [he, List.length_map, digitLetters_length]
  have h := orbitCharge (digits t u) (E g.val) (cost g.val) gap _ (r g) (c g)
    len.le (hr g t u hu) (hc g t u hu)
  have pos : 0 < (digits t u).length := by rw [len]; positivity
  split at h
  · rename_i hem
    cases hw : digits t u with
    | nil => simp [hw] at pos
    | cons => simp [hw] at hem
  · exact h

/-- Simultaneous choice of the two error matrices and of the actual
charge for every selected conjugate. The boundary function is the
letter cost supplied by coordinate_stream_bound. -/
theorem orbitLetterCharge {k m : ℕ} (hk : 0 < k) (good : G → Prop)
    (τ : G → K →+* ℂ) (Z : Ξ → Matrix X X K)
    (U : G → Ξ → Matrix X X ℂ) (rankCost cost : G → Ξ → ℕ)
    (digits : T → ℤ → List Ξ)
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (hd : ∀ t u, ∀ a ∈ digits t u, ∃ l, boundedLetter m l ∧ encode t l = a)
    {B α b : ℝ} (hb : b + α ≤ B) (ha : 0 ≤ α)
    (h : ∀ g, good g → ∀ t l, boundedLetter m l →
      let a := encode t l
      ∃ L E : Matrix X X ℂ, (Z a).map (τ g) = U g a + L + E ∧
        L.rank ≤ rankCost g a ∧ (∀ i j, ‖U g a i j‖ ≤ b) ∧ ∀ i j, ‖E i j‖ ≤ α)
    (bad : Finset G) (hg : ∀ g : ↥bad, good g.val)
    (window : T → ℤ → Prop) (gap : ℕ) (r c : ↥bad → ℕ)
    (hex : ∀ t u, window t u → ∃ d : Fin k → ℤ,
      digits t u = (digitLetters m d).map (encode t))
    (hcap : ∀ g : ↥bad, ∀ t l, boundedLetter m l →
      rankCost g.val (encode t l) ≤ r g ∧ cost g.val (encode t l) ≤ c g) :
    ∃ L E : G → Ξ → Matrix X X ℂ,
      (∀ g, good g → ∀ t u, ∀ a ∈ digits t u,
        (Z a).map (τ g) = U g a + L g a + E g a ∧
        (∀ i j, ‖U g a i j‖ ≤ B ∧ ‖U g a i j + E g a i j‖ ≤ B ∧ ‖E g a i j‖ ≤ α) ∧
        (L g a).rank ≤ rankCost g a) ∧
      ∀ g : ↥bad, ∀ t u, window t u →
        digitCost gap (fun _ : Unit => digits t u) (L g.val) (cost g.val) () ≤
          k * (3 * 2^k) * (r g + c g) := by
  obtain ⟨L,E,hs⟩ := orbitLetter good τ Z U rankCost digits encode hd hb ha h
  refine ⟨L,E,hs,orbitChargeDigits hk encode bad window digits L cost gap r c hex ?_ ?_⟩
  · intro g t u _ a hm
    refine (hs g.val (hg g) t u a hm).2.2.trans ?_
    obtain ⟨l,hl,rfl⟩ := hd t u a hm
    exact (hcap g t l hl).1
  · intro g t u _ a hm
    obtain ⟨l,hl,rfl⟩ := hd t u a hm
    exact (hcap g t l hl).2

end Q484.Upper
