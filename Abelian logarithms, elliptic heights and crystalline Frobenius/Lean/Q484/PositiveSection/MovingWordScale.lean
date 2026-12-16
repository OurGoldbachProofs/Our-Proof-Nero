import Q484.PositiveSection.MovingWordInputs
import Q484.PositiveSection.MovingDenScale
import Q484.PositiveSection.MovingMScale
import Q484.PositiveSection.MovingMergeScale
import Q484.PositiveSection.MovingMassScale
import Q484.PositiveSection.MovingHeightScale

namespace Q484.PositiveSection
open Q484.General Q484.Smooth Q484.Compression Q484.Corners Q484.Upper
open NumberField Q484.Local MvPolynomial
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

variable {α β σ K G Ξ V : Type} [Fintype V] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
    [Group G] [Fintype G] [DecidableEq G] {d N k : ℕ} [NeZero N]
    (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (full : Finset σ) (m J J₀ : ℕ)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (s : Ξ → ℤ)
    (w : ↥(allSelections α (β × Fin d)) → σ → MvPolynomial V K)
    (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N)

theorem movingWordScale [Nonempty α] [Nonempty β] {T : Type}
    (U : T → Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (n degree : ℕ) {B₀ H₀ : ℝ}
    (hd : ∀ v u i j, (U v u i j).totalDegree ≤ degree)
    (a : InfinitePlace K → ℝ)
    (hA : ∀ (τ : InfinitePlace K) v u i j e, ‖τ.embedding ((U v u i j).coeff e)‖ ≤ a τ)
    (hmax : ∀ τ, a τ ≤ B₀)
    (henv : jointEnvelope (fun z => ∃ v u i j e, (U v u i j).coeff e = z) H₀)
    (hs : ∀ l, s l = 1 ∨ s l = -1)
    (c D : ℕ) (b : ℝ) (hc : 0 < c) (hb : 0 ≤ b)
    (hden : ∀ i j a, (c : K) * (w i j).coeff a ∈ (integralClosure ℤ K).toSubring)
    (hdw : ∀ i j, (w i j).totalDegree ≤ D)
    (hall : ∀ (τ : K →+* ℂ) i j a, ‖τ ((w i j).coeff a)‖ ≤ b)
    (hχ : ∀ r, Function.Injective (χ r)) (hζ : ζ ^ N = 1)
    (hdeg : (J + full.card * (m-1))*D ≤ degree)
    (corr : Matrix (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀)))
      (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))) K)
    (E : Ideal (𝓞 K)) (hE : E ≠ ⊥) (Hcorr : ℝ)
    (hclear : ∀ i j, IdealClears E (corr i j))
    (hbound : ∀ (τ : K →+* ℂ) i j, ‖τ (corr i j)‖ ≤ Hcorr)
    (S R : ℝ) (hS : 1 ≤ S) (hR : 16 ≤ R) (hlog : Real.log S ≤ R)
    (hg : (Fintype.card (α × β → G) : ℝ) ≤ Real.exp (S*R))
    (hcu : (c:ℝ) ≤ Real.exp R)
    (ht : ((J + full.card * (m-1) : ℕ):ℝ) ≤ S*R)
    (hD : (D:ℝ) ≤ R) (hv : (Fintype.card V : ℝ) ≤ R)
    (ha : (Fintype.card ↥(allSelections α (β × Fin d)):ℝ) ≤ Real.exp R)
    (hσ : (Fintype.card σ : ℝ) ≤ Real.exp R)
    (hb₁ : 1 ≤ b) (hbu : b ≤ Real.exp R) (hj : 1+(J₀:ℝ) ≤ Real.exp R)
    (hy : (Fintype.card (α × β) : ℝ) ≤ R)
    (hx : (Fintype.card (Subtype P₀ × ((RetainedBox full m J × (α × β → G)) ×
      (α × β → JetIndex d J₀))) : ℝ) ≤ Real.exp (S*R))
    (hcu' : Hcorr ≤ Real.exp (S*R)) (hbu' : B₀ ≤ Real.exp (S*R))
    (hh : H₀ ≤ S*R) (he : normalizedLogNorm E ≤ S*R)
    (hdu : (degree:ℝ) ≤ S*R) (hn : (n:ℝ) ≤ R) :
    let terms := fun v => movingMaskPolynomial P₀ full m J J₀ letter
      (movingBlocks P₀ full m J J₀ s w χ ζ Q) corr (U v)
    let deg := n * (Fintype.card (α × β) * degree)
    (deg:ℝ) ≤ S*R^18 ∧
    jointEnvelope (fun z => ∃ v : T, ∃ L : List Ξ, L.length ≤ n ∧
      ∃ i j e, ((L.map (terms v)).prod i j).coeff e = z) (S*R^18) ∧
    ∀ v (L : List Ξ), L.length ≤ n → ∀ i j,
      let p := (L.map (terms v)).prod i j
      p.totalDegree ≤ deg ∧ ∀ τ : K →ₐ[ℚ] ℂ, ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤
        (2:ℝ) ^ (S*R^18) := by
  intro terms deg
  let t := J + full.card * (m-1)
  let den := Fintype.card (α × β → G) * (c^t * t.factorial)
  let M := (1 + ((D:ℝ)+1)^Fintype.card V * (Fintype.card ↥(allSelections α (β × Fin d)) *
        (Fintype.card σ : ℝ) * b * (1 + J₀ : ℝ)^Fintype.card (α × β))) ^ t
  let X := Subtype P₀ × ((RetainedBox full m J × (α × β → G)) × (α × β → JetIndex d J₀))
  let Y := Fintype.card (α × β)
  let B₁ := Fintype.card X * M * Hcorr
  let B := max 1 (max B₀ B₁)
  let H := H₀ + (Real.log den + normalizedLogNorm E + Real.log (max 1 B₁))
  have hden' := movingDenScale S R _ c t hS hR hlog hg hcu ht
  have hm : M ≤ Real.exp (S*R^6) := movingMScale S R D _ _ _ J₀ Y t b
    hS hR hD hv ha hσ hb₁ hbu hj hy ht
  have hm0 : 0 ≤ M := by unfold M; positivity
  obtain ⟨hB,hH⟩ := movingMergeScale S R (Fintype.card X) M Hcorr B₀ H₀
    (Real.log den) (normalizedLogNorm E) hS hR hx hm0 hm hcu' hbu' hh hden' he
  have hheight := movingHeightScale S R _ Y degree _ n H hS hR hx hy hdu hv hn hH
  have hmass := movingMassScale S R _ Y degree _ n B hS hR hx hy hdu hv hn
    (le_max_left _ _) hB
  obtain ⟨hen,hfamily⟩ := movingWordInputs P₀ full m J J₀ letter s w χ ζ Q U n degree
    hd a hA hmax henv hs c D b hc hb hden hdw hall hχ hζ hdeg corr E hE Hcorr hclear hbound
  refine ⟨?_, ?_, ?_⟩
  · have hr : 1 ≤ R := by linarith
    have hs0 : 0 ≤ S := by linarith
    unfold deg
    rw [Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ R * (R * (S*R)) := by gcongr
      _ = S * R^3 := by ring
      _ ≤ S * R^18 := by gcongr <;> norm_num
  · obtain ⟨f,a',hf,ha',hfin,hinf,hcost⟩ := hen
    exact ⟨f,a',hf,ha',hfin,hinf,fun z => (hcost z).trans hheight⟩
  · intro v L hL i j
    obtain ⟨hp,hτ⟩ := hfamily v L hL i j
    exact ⟨hp,fun τ => (hτ τ).trans hmass⟩

#print axioms movingWordScale
end Q484.PositiveSection
