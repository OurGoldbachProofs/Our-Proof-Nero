import Q484.Upper.TowerHeight
namespace Q484.Upper
open Q484.Smooth Q484.Corners Q484.Compression Q484.Scales
open scoped Classical
set_option quotPrecheck false
variable {k₁ d : ℕ} (β : Type) [Fintype β] [DecidableEq β]
local notation "S₁" => (allSelections (Fin k₁) (β × (Fin d)))
local notation "P₁" => ↥((fullSelectionIndices (Fin k₁) (β × (Fin d)))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin k₁) → β))
structure TowerEnvelope (N m J J₀ B R size D₁ : ℕ)
    (R₀ z a₀ C₁ H δ tol b₁ H₁ v a : ℝ)
    (M₀ D' : Fin k₁ → Matrix (Fin d) (Fin d) ℂ)
    (h : (Fin k₁ → Fin d) → ℂ) : Prop where
  htarget : ∀ g, ‖globalFullTransform M₀ h g‖ + δ ≤ H
  hδ : 0 ≤ δ
  hJ₀ : 0 < J₀
  hB : 1 ≤ B
  hBN : B ≤ N
  hP : ((N:ℝ)*J₀)^Fintype.card (Fin k₁) ≤ (2:ℝ)^(R₀^z)
  hR : 2 ≤ R
  hJ : 0 < J
  hd : 0 < (F₁ᶜ).card
  budget : R ^ 18 * ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card (Fin k₁) * m)) ≤ J
  hpos : 0 < d
  hb₁ : 1 ≤ b₁
  hM : ∀ t i j, ‖M₀ t i j‖ ≤ b₁
  hD : ∀ t i j, ‖D' t i j‖ ≤ b₁
  hH₁ : 0 ≤ H₁
  hroot : 1 + d * (b₁ * (N + (N : ℝ) * J₀)) ≤ Real.exp H₁
  hv₁ : (size:ℝ) * (Real.exp (J₀ * H₁) ^ Fintype.card ((Fin k₁) × β) *
      globalProperEntryBound (Fin k₁) β d m J b₁) ≤ v
  ha₁ : (size:ℝ) * (globalProperEntryBound (Fin k₁) β d m J b₁ *
      simplexLoss d J₀ b₁ ^ Fintype.card ((Fin k₁) × β)) ≤ a
  hsize : 4*R^3*Fintype.card ((Fin k₁) × β)*d*(J+(F₁).card*(m-1)) ≤ J₀
  hR₀ : 12 ≤ R₀
  hz : 0 ≤ z
  hv₀ : 0 ≤ v
  hb : 0 ≤ (cornerEntryBound (Fin k₁) β (Fin d) m J ((N:ℝ)*J₀) H)
  ha : 0 ≤ a
  hX : (size : ℝ) ≤ 2^((m:ℝ)*R₀^z)
  uv : v ≤ 2^((m:ℝ)*R₀^z)
  ub : (cornerEntryBound (Fin k₁) β (Fin d) m J ((N:ℝ)*J₀) H) ≤ 2^((m:ℝ)*R₀^z)
  ua : a ≤ 2^((m:ℝ)*R₀^z)
  hs : (Fintype.card (P₁ ⊕ ((Fin k₁) → β)) : ℝ) ≤ 2^(R₀^z)
  hκ : (Fintype.card ↥S₁ : ℝ) ≤ 2^(R₀^z)
  hH : 1 ≤ H
  hH' : H ≤ 2^(R₀^z)
  hj : (J:ℝ) ≤ m*R₀^z
  hf : ((F₁).card:ℝ) ≤ R₀^z

  hB' : ((B^Fintype.card (Fin k₁):ℕ):ℝ) ≤ 2^(R₀^z)
  hside : (B:ℝ) ≤ (m:ℝ)*(D₁:ℝ)^(2*a₀)*R₀^C₁
  hm : 4 ≤ m
  hpoly : (m:ℝ)*R₀^z ≤ ((m^3:ℕ):ℝ)
  hr : R₀ ≤ R
  ht : 12 ≤ R₀^z
  htol : 0 ≤ tol
  hscale : (2:ℝ)^((m:ℝ)*R₀^(2*z+2)) * δ ≤
      tol

end Q484.Upper
