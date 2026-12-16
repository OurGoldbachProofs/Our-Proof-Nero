import Q484.CompareFull.RawMoving
import Q484.CompareFull.SingleDen
import Q484.CompareFull.JetCost
import Q484.CompareFull.JetNorm
import Q484.CompareFull.JetDen
import Q484.CompareFull.MovingHeight
import Q484.CompareFull.LocalModel
namespace Q484.CompareFull
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000

open Q484.PositiveSection
theorem singleBudget {M D : ℕ → ℕ} (scale : PaperScale M D)
    {k d c₀ : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (hc₀ : 0 < c₀)
    (A u : ℝ) (hu : 45 ≤ u) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    ∀ [NeZero N] [Nonempty β] {G K : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K]
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (ζ : K) (hroot : ζ ^ N = 1)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → (P₁ ⊕ (Fin k → β)) → K)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hdv : ∀ i j, (c₀:K)*v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ b)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (den : Ideal (𝓞 K)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*R^u*Real.log 2)
    (hden : ∀ r w i j, IdealClears den (left r w i j))
    (hsize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let P := allowedLabels β (S : Set ((Fin k → Fin d) → ZMod N))
    let T₁ := RetainedBox full m J
    let right := jetRight χ q full J J₀ v ζ P m
    let single := singleLetters T₁ (Subtype P) left right
    ∃ den' : Ideal (𝓞 K), den' ≠ ⊥ ∧
      normalizedLogNorm den' ≤ (m:ℝ)*R^(u+1)*Real.log 2 ∧
      (∀ a i j, IdealClears den' (single a i j)) ∧
      (∀ a (τ : K →+* ℂ) i j, ‖τ (single a i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^(u+1))) := by
  filter_upwards [jetCost scale hk hdim hc₀, jetNorm scale hk hdim A,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)] with i cost norm hr
  intro m N β R J₀ J P₁ full nz nb G K _ _ _ _ _ S q hq χ hχ ζ hroot v b hb hb' hdv hall
    left den hne hlog hden hsize P T₁ right single
  obtain ⟨hE,he⟩ := cost (K := K) q hq
  obtain ⟨hd,hs⟩ := jetDen χ q full J J₀ v ζ P m hχ hroot hdv hall hb
  obtain ⟨hne',heq,hd',hs'⟩ := singleDenProduct T₁ (Subtype P) left right den _ hne hE
    (by positivity : 0 ≤ (2:ℝ)^((m:ℝ)*R^u)) hden hsize hd hs
  have hR : 2 ≤ R := hr
  have hR' : 1 ≤ R := by linarith
  have hR₀ : 0 < R := by linarith
  have hu' : (m:ℝ)*R^45 ≤ (m:ℝ)*R^u := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR' (by norm_num; exact hu)
  have hmul : (m:ℝ)*R^u + (m:ℝ)*R^u ≤ (m:ℝ)*R^(u+1) := by
    rw [Real.rpow_add hR₀, Real.rpow_one, ← mul_assoc, ← mul_two]
    exact mul_le_mul_of_nonneg_left hR (by positivity)
  have ha := le_trans (le_add_of_nonneg_right (by positivity)) hmul
  refine ⟨_, hne', ?_, hd', ?_⟩
  · rw [heq]
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    refine (add_le_add hlog he).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right ((add_le_add le_rfl hu').trans hmul) hl
  · intro a τ i j
    exact (hs' a τ i j).trans (max_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha)
      ((norm hb hb').trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hu'.trans ha))))

#print axioms singleBudget
end Q484.CompareFull
