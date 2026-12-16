import Q484.Stopping.TargetGridKey
import Q484.Stopping.IndexCard
import Q484.Smooth.GlobalPassive
import Q484.Smooth.MultiJointLift
import Q484.Smooth.OrbitEquiv
import Q484.MovingCompare.OrbitRegisterCard

namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Q484.Corners Q484.Compression Q484.MovingCompare
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k d B N m : ℕ} [NeZero N] {G : Type}
local notation "P₁" => ↥((fullSelectionIndices (Fin k) (Fin B × Fin d))ᶜ)
local notation "F₁" => collapsedFull P₁ (Fin k → Fin B)

def principalLabels (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) (B : ℕ) :
    Subtype (allowedLabels (Fin B) (S : Set ((Fin k → Fin d) → ZMod N))) ≃
      (↥(collapsedFull ↥((fullSelectionIndices (Fin k) (Fin B × Fin d))ᶜ)
        (Fin k → Fin B)) → Multiplicative S) ×
      (↥((fullSelectionIndices (Fin k) (Fin B × Fin d))ᶜ) → ZMod N) :=
  (allowedLabelEquiv (Fin B) (S : Set ((Fin k → Fin d) → ZMod N))).trans
    ((Equiv.prodComm _ _).trans
      ((Equiv.arrowCongr (collapsedEquiv _ _).symm
        (Multiplicative.ofAdd : S ≃ Multiplicative S)).prodCongr (Equiv.refl _)))

def principalRows (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) (m : ℕ) {J₀ J H : ℕ}
    (row : ((P₁ → ZMod N) × (Fin k × Fin B → JetIndex d J₀ × G)) ×
      JetIndex (F₁ᶜ).card J ≃ Fin H) :
    Subtype (allowedLabels (Fin B) (S : Set ((Fin k → Fin d) → ZMod N))) ×
      ((RetainedBox F₁ m J × (Fin k × Fin B → G)) × (Fin k × Fin B → JetIndex d J₀)) ≃
      Fin H × (↥F₁ → Fin m × Multiplicative S) :=
  ((Equiv.refl _).prodCongr (multiJointRows (RetainedBox F₁ m J)
    (Fin k × Fin B) G d J₀)).trans (globalPassiveRow (principalLabels S B)
      (orbitEquiv F₁ m J (Multiplicative S)) row)

def principalKey {n : ℕ} (coord : Fin n ≃ ↥F₁ × (Fin k → Fin d)) :
    Fin n ↪ (Fin k → Option (Fin B × Fin d)) :=
  targetGridEmbedding (Equiv.refl (Fin k → Fin d)) coord

theorem principalIndex [Nonempty (Fin B)] [Fintype G] (hk : 2 ≤ k) (hd : 0 < d)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (qG : Fin k × Fin B → G → Fin d → ZMod N)
    (hindex : S.index = m) (hqG : ∀ r, Function.Bijective (qG r)) (J₀ J : ℕ) :
    let slots := k*(B*d)
    let W₀ := (Fin k × Fin B → JetIndex d J₀)
    let W := (P₁ → ZMod N) × (W₀ × (Fin (slots-k) → Fin N))
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J ×
      (((P₁ → ZMod N) × W₀) × (Fin slots → Fin N)))
    m * Fintype.card (Multiplicative S) = N^(d^k) ∧
    Nonempty (((P₁ → ZMod N) × (Fin k × Fin B → JetIndex d J₀ × G)) ×
      JetIndex (F₁ᶜ).card J ≃ Fin H₀) ∧
    Nonempty (((Fin k → Fin N) × (W × JetIndex (F₁ᶜ).card J)) ≃ Fin H₀) ∧
    Nonempty (Fin (d^k*(F₁).card) ≃ ↥F₁ × (Fin k → Fin d)) := by
  intro slots W₀ W H₀
  have hB : 0 < B := by simpa only [Fintype.card_fin] using (Fintype.card_pos (α := Fin B))
  have hslots : k ≤ slots := Nat.le_mul_of_pos_right _ (Nat.mul_pos hB hd)
  let r : Fin k × Fin B := (⟨0, by omega⟩, ⟨0,hB⟩)
  have hg : Fintype.card G = N^d := by
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
      Fintype.card_congr (Equiv.ofBijective (qG r) (hqG r))
  refine ⟨?_,⟨Fintype.equivFinOfCardEq ?_⟩,⟨Fintype.equivFinOfCardEq ?_⟩,
    ⟨Fintype.equivOfCardEq ?_⟩⟩
  · rw [← index_card_multiplicative S m hindex,
      Fintype.card_congr (Multiplicative.toAdd :
        Multiplicative ((Fin k → Fin d) → ZMod N) ≃ _),
      Fintype.card_fun, ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · simp only [H₀, W₀, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hg]
    rw [mul_pow, ← pow_mul, show d * (k * B) = slots by unfold slots; ring]
    ring
  · have hw := orbit_register_width hslots N (P₁ → ZMod N) W₀
    simp only [H₀, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, W, W₀] at hw ⊢
    rw [hw]
    ring
  · rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin,Fintype.card_fin,mul_comm]

#print axioms principalIndex
end
end Q484.CompareFull

