import Q484.Main.UniformReceiving
import Q484.Division.ReceivingResidual

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout Q484.Main Filter
open scoped CategoryTheory.MonObj Fin.CommRing Classical
namespace Q484.Local
noncomputable section

variable {n N gridCount C : ℕ} [NeZero N]

def receivingSmallSets (bad : Fin N → Finset (Fin n → ZMod N))
    (x : Fin gridCount → FullGrid (Fin n) N)
    (j : Fin gridCount × Option (Fin n)) : Finset (Fin n → ZMod N) :=
  (bad (x j.1).1).image (fun y => y - (match j.2 with
    | none => (x j.1).2.1
    | some i => (x j.1).2.2 i))

theorem receivingSmallSets_count (bad : Fin N → Finset (Fin n → ZMod N))
    (hc : ∀ i, (bad i).card * N^2 ≤ 2*C * Nat.card (Fin n → ZMod N))
    (x : Fin gridCount → FullGrid (Fin n) N)
    (j : Fin gridCount × Option (Fin n)) :
    (receivingSmallSets bad x j).card * N^2 ≤ 2*C * Nat.card (Fin n → ZMod N) := by
  unfold receivingSmallSets
  exact (Nat.mul_le_mul_right _ Finset.card_image_le).trans (hc (x j.1).1)

variable {K D L : Type} [Field K] [Field D] [Algebra K D]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)
    (Z : E.total.left.Opens) {J : Type} (Y : J → Γ(E.total.left,Z)) (B : ℝ)
    (Q : E.ambientPoints D) (label : (Fin n → ZMod N) →+ E.ambientPoints D)
    (σ : D →ₐ[K] L) (z : E.ambientPoints L)

/-- Both evaluations use the original receiving model. -/
def receivingGood (x : Fin gridCount → FullGrid (Fin n) N) : Prop :=
  ∀ (i : Fin gridCount) (j : Option (Fin n)),
    rowBound E Z Y B (receivingPoints E σ (gridBlock Q label (x i) j)) ∧
    rowBound E Z Y B (receivingResidual E Q label σ z (x i) j)

set_option maxHeartbeats 2200000 in
theorem receivingSmallSets_cover (b : Fin n → ZMod N)
    (bad : Fin N → Finset (Fin n → ZMod N))
    (hs : ∀ (j : ℕ) y, receivingPoints E σ (j • Q + label y) =
      receivingPoints E σ (label (y + j • b)) + j • z)
    (hb : ∀ j : Fin N, ∀ y ∉ bad j,
      rowBound E Z Y B (receivingPoints E σ (label y)) ∧
      rowBound E Z Y B (receivingPoints E σ (label (y + j.val • b))) ∧
      rowBound E Z Y B (receivingPoints E σ (j.val • Q + label y)))
    (x : Fin gridCount → FullGrid (Fin n) N)
    (a : Fin gridCount × Option (Fin n) → Fin n → ZMod N)
    (h : ¬ receivingGood E Z Y B Q label σ z
      (x + orderedTorsionEmbed (Fin n) N gridCount a)) :
    ∃ j, a j ∈ receivingSmallSets bad x j := by
  by_contra! ha
  apply h
  intro i j
  cases j with
  | none =>
    have hy : (x i).2.1 + a (i,none) ∉ bad (x i).1 := by
      intro hm
      apply ha (i,none)
      exact Finset.mem_image.mpr ⟨_, hm, add_sub_cancel_left _ _⟩
    obtain ⟨_, hres, hact⟩ := hb (x i).1 _ hy
    change rowBound E Z Y B (receivingPoints E σ
        (((x i).1 + (0 : Fin N)).val • Q + label ((x i).2.1 + a (i,none)))) ∧
      rowBound E Z Y B (receivingPoints E σ
        (((x i).1 + (0 : Fin N)).val • Q + label ((x i).2.1 + a (i,none))) -
          ((x i).1 + (0 : Fin N)).val • z)
    rw [add_zero]
    refine ⟨hact, ?_⟩
    rw [hs, add_sub_cancel_right]
    exact hres
  | some l =>
    have hy : (x i).2.2 l + a (i,some l) ∉ bad (x i).1 := by
      intro hm
      apply ha (i,some l)
      exact Finset.mem_image.mpr ⟨_, hm, add_sub_cancel_left _ _⟩
    have ht := (hb (x i).1 _ hy).1
    change rowBound E Z Y B (receivingPoints E σ (label ((x i).2.2 l + a (i,some l)))) ∧
      rowBound E Z Y B (receivingPoints E σ (label ((x i).2.2 l + a (i,some l))) - 0)
    rw [sub_zero]
    exact ⟨ht, ht⟩

theorem receiving_shift_linear (b : Fin n → ZMod N) (j : ℕ) (y : Fin n → ZMod N) :
    receivingPoints E σ (j • Q + label y) =
      receivingPoints E σ (label (y + j • b)) +
        j • (receivingPoints E σ Q - receivingPoints E σ (label b)) := by
  rw [map_add, map_nsmul, map_add label, map_nsmul label, map_add, map_nsmul, smul_sub]
  abel

section Levels
variable {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω] [CharZero L]

set_option maxHeartbeats 2800000 in
theorem receivingRows_tests (e : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    (k : ℕ) (m : ℕ → ℕ) (F : ℕ → IntermediateField K Ω)
    (R : ∀ r, fieldRows E.total (F r))
    (lab : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (F r))
    (rows : receivingRows E e v Z Y B k m F R lab) :
    ∃ C : ℕ, ∀ᶠ r in atTop, ∀ [NeZero (m r ^ k)], ∀ τ : F r →ₐ[K] L,
      ∃ b : Fin n → ZMod (m r ^ k), ∃ bad : Fin (m r ^ k) → Finset (Fin n → ZMod (m r ^ k)),
      receivingPoints E τ (R r) - receivingPoints E τ (lab r b) =
        e ((((m r ^ k : ℕ) : L))⁻¹ • v) ∧
      ∀ (d : ℕ) (x : Fin d → FullGrid (Fin n) (m r ^ k)),
      (∀ j, (receivingSmallSets bad x j).card * (m r ^ k)^2 ≤
        2*C * Nat.card (Fin n → ZMod (m r ^ k))) ∧
      ∀ a : Fin d × Option (Fin n) → Fin n → ZMod (m r ^ k),
        ¬ receivingGood E Z Y B (R r) (lab r) τ
          (receivingPoints E τ (R r) - receivingPoints E τ (lab r b))
          (x + orderedTorsionEmbed (Fin n) (m r ^ k) d a) →
        ∃ j, a j ∈ receivingSmallSets bad x j := by
  obtain ⟨C, hc⟩ := rows
  refine ⟨C, ?_⟩
  filter_upwards [hc] with r hr
  intro inst τ
  obtain ⟨b, _, hs, hb⟩ := hr τ
  choose bad hcard hgood using hb
  refine ⟨b, fun j => bad j.val, ?_, ?_⟩
  · have h := hs 1 0
    rw [one_smul, map_zero, add_zero, one_smul, zero_add, Nat.cast_one, one_div] at h
    exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))
  intro d x
  refine ⟨receivingSmallSets_count _ (fun i => hcard i.val) x, ?_⟩
  intro a ha
  exact receivingSmallSets_cover E Z Y B (R r) (lab r) τ _ b
    (fun j => bad j.val) (receiving_shift_linear E (R r) (lab r) τ b)
    (fun j => hgood j.val) x a ha

end Levels

end
end Q484.Local

