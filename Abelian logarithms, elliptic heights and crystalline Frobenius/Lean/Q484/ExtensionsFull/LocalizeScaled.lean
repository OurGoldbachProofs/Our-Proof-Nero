import Q484.ExtensionsFull.LocalizeData
import Q484.ExtensionsFull.ScaleShapeLocal
import Q484.ExtensionsFull.LocalizeCost
noncomputable section
namespace Q484.ExtensionsFull
open Q484.Upper
variable {Pwide : ℝ}
open Q484.Corners
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β Ξ ι : Type} {d J₀ : ℕ} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)]
    [Fintype ι]
    {N k m J : ℕ} [NeZero N]

local notation "W₀" => (α × β → JetIndex d J₀)
local notation "S₁" => (allSelections α (β × (Fin d)))
local notation "P₁" => ↥((fullSelectionIndices α (β × (Fin d)))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))

local notation "G₁" => (α × (β × (Fin d)))

open Q484.Stopping
variable (r₀ : (α → Fin d) ≃ ι) (Sg : AddSubgroup (ι → ZMod N))
    (s : Ξ → ℤ)
local notation "S" => (Sg.map (targetEquiv N r₀).toAddMonoidHom)
local notation "Λ" => (S : Set ((α → (Fin d)) → ZMod N))
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W₀ × I₁)

open Q484.Tensor Q484.Scales

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
local notation "I₂" => (α × β → JetIndex d J₀ × G)
local notation "Ω₂" => (T₁ × Y₁ × I₂)

variable (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop) [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
local notation "X₀" => (Subtype P₀ × ((T₁ × (α × β → G)) × W₀))

variable {K₀ : Type} [Field K₀] [NumberField K₀] (τ : K₀ →+* ℂ) (Z₀ : Ξ × (α × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K₀)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (admissible : Ξ → Prop)
    (M₀ : α → Matrix (Fin d) (Fin d) ℂ) (h : (α → Fin d) → ℂ)
    

open Q484.Scales Filter
def LocalizeRaw (w : ↥S₁ → P₁ ⊕ (α → β) → K₀) (χ : α × β → G → G →* K₀ˣ)
    (ζ : K₀) (Q : α × β → G → Fin d → ZMod N) (L : ℕ) (mass Zbound ε rankFactor : ℝ) : Prop :=
  ∃ (qG : α × β → G → Fin d → ZMod N)
    (p : Subtype P₀ ≃ Y₁) (κ : (ZMod N)ˣ) (g : Matrix (Fin d) (Fin d) (ZMod N))
    (den : ℕ) (bound : ℝ),
    (∀ r, Function.Bijective (qG r)) ∧
    (∀ r, Function.Injective (χ r)) ∧
    (∀ l, (p l).val = globalRelabel κ g l.val) ∧
    τ ζ = ZMod.stdAddChar κ.val ∧
    (∀ r a j, ∑ i, qG r a i * g i j = (κ : ZMod N) * Q r a j) ∧
    (∀ r a c, qG r (a * c) = qG r a + qG r c) ∧
    (∀ r a c, χ r (a * c) = χ r a * χ r c) ∧
    (∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices α (β × Fin d))
      (fullDirectionMatrix β h) c j) ∧
    (∀ i j, (den : K₀) * w i j ∈ (integralClosure ℤ K₀).toSubring) ∧
    0 ≤ bound ∧ (∀ ψ : K₀ →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ bound) ∧
    ∀ l, admissible l → ∀ f, letter l = Sum.inl f → ∀ a : α × β,
      ∃ P W : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
        P * simplexSampleU τ (χ a) J₀ (M₀ a.1) (qG a) =
          simplexSampleU τ (χ a) J₀ (M₀ a.1) (qG a) * W ∧
        (∀ x y, W x y ≠ 0 → ∀ i,
          (((qG a x.2 i).val : ℤ) + N * (x.1.val i : ℤ) -
           ((qG a y.2 i).val + N * (y.1.val i : ℤ))).natAbs ≤ L) ∧
        (∀ i j, ‖W i j‖ ≤ mass) ∧
        (∀ i j, ‖(Z₀ (l,a)).map τ i j‖ ≤ Zbound) ∧
        ∃ H E, (Z₀ (l,a)).map τ = P + H + E ∧ (H.rank : ℝ) ≤ rankFactor * Fintype.card (JetIndex d J₀ × G) ∧
          ∀ i j, ‖E i j‖ ≤ ε


end Q484.ExtensionsFull
namespace Q484.ExtensionsFull
open Q484.Upper Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open Q484.Scales Filter
open scoped Classical
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

private theorem register_count {m D : ℕ → ℕ} (scale : PaperScale m D)
    {j : ℕ} (hj : 2 ≤ j) :
    ∀ᶠ i in atTop, Fintype.card (Fin j × Fin ⌈X (m i)^3⌉₊) ≤ auxU j (m i) := by
  have ht : Tendsto (fun i => Real.log (m i : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp scale.m_top)
  filter_upwards [ht.eventually (eventually_ge_atTop (2*(j:ℝ)*Real.log 2))] with i hi
  have hx : 2*(j:ℝ) ≤ X (m i) := by
    unfold X Real.logb
    exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hi
  have h₁ : 1 ≤ X (m i) := by
    have : (2:ℝ) ≤ j := by exact_mod_cast hj
    linarith
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  refine le_trans ?_ (Nat.le_ceil _)
  have hc : (⌈X (m i)^3⌉₊ : ℝ) ≤ 2*X (m i)^3 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ X (m i)^3 by positivity), show (1:ℝ) ≤ X (m i)^3 from one_le_pow₀ h₁]
  calc
    _ ≤ (j:ℝ) * (2*X (m i)^3) := by gcongr
    _ = 2*(j:ℝ) * X (m i)^3 := by ring
    _ ≤ X (m i) * X (m i)^3 := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = X (m i)^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ h₁ (by omega)

private theorem rank_fraction_scaled {R K : ℝ} (hr : 2 ≤ R) (hk : K ≤ R)
    {u v : ℕ} (h : (u:ℝ) ≤ K * R^(-30:ℝ) * v) :
    u * (2 * ⌈R⌉₊^8) ≤ v := by
  have hp : 0 < R := by linarith
  have hc : (⌈R⌉₊ : ℝ) ≤ R^2 := by nlinarith [Nat.ceil_lt_add_one hp.le]
  have hpow : R^(-30:ℝ) = (R^30)⁻¹ := by rw [Real.rpow_neg hp.le]; norm_cast
  rw [hpow] at h
  have h₁ : 1 ≤ R := by linarith
  have h₂ : (u:ℝ) * (2 * (⌈R⌉₊:ℝ)^8) ≤ v := calc
    _ ≤ (R * (R^30)⁻¹ * v) * (R * (R^2)^8) := by
      exact mul_le_mul (h.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
    _ = R^18 * v / R^30 := by field_simp <;> ring
    _ ≤ v := (div_le_iff₀ (by positivity)).mpr (by
      rw [mul_comm (v:ℝ)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ (by decide)) (by positivity))
  exact_mod_cast h₂

theorem localizeScaled {m D : ℕ → ℕ} (scale : PaperScale m D)
    {j : ℕ} (hj : 2 ≤ j) {a : ℝ} (ha : 0 < a) (d : ℕ) (hd : 0 < d)
    (s C : ℝ) (hC : s+20 ≤ C) (F C₀ power z T' : ℝ) (hC₀ : 0 ≤ C₀)
    (hz : F+1 ≤ 10*z) (hT' : max C₀ power+2 ≤ T') (K : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let N := (m i)^j
      let P := precision a (m i) (D i)
      let β := Fin ⌈X (m i)^3⌉₊
      let k := j*(⌈X (m i)^3⌉₊*d)
      ∀ {G ι Ξ K₀ : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype ι]
        [Field K₀] [NumberField K₀] [NeZero N] {J₀ : ℕ}
        (r₀ : (Fin j → Fin d) ≃ ι) (Sg : AddSubgroup (ι → ZMod N))
        (P₀ : (↥(allSelections (Fin j) (β × Fin d)) → ZMod N) → Prop)
        [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
        (τ : K₀ →+* ℂ)
        (Z₀ : Ξ × (Fin j × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K₀)
        (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (admissible : Ξ → Prop)
        (M₀ : Fin j → Matrix (Fin d) (Fin d) ℂ) (h : (Fin j → Fin d) → ℂ)
        (e : Fin k ≃ Fin j × β × Fin d)
        (w : ↥(allSelections (Fin j) (β × Fin d)) →
          ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ) ⊕ (Fin j → β) → K₀)
        (χ : Fin j × β → G → G →* K₀ˣ) (ζ : K₀)
        (Q : Fin j × β → G → Fin d → ZMod N),
      LocalizeRaw r₀ Sg P₀ τ Z₀ letter admissible M₀ h w χ ζ Q
        ⌈P*R^s⌉₊ ((2:ℝ)^(P*R^F)) ((2:ℝ)^(P*R^C₀))
        ((2:ℝ)^(-P*R^T')) (K*R^(-30:ℝ)) →
      LocalizeData r₀ Sg P₀ τ Z₀ letter admissible M₀ h e
        ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*R^C⌋₊ ⌈R⌉₊ ((2:ℝ)^(-3*P*R^power))
        w χ ζ Q ((2:ℝ)^(P*R^(10*z))) := by
  filter_upwards [scaleLocalize scale hj ha d s C hC, register_count scale hj,
    localized_cost_dual scale ha j F C₀ power z T' hC₀ hz hT',
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (max 2 K)),
    scale.m_top.eventually (eventually_ge_atTop 2)] with i shape count cost hR hm
  intro R N P β k G ι Ξ K₀ _ _ _ _ _ _ _ J₀ r₀ Sg P₀ _ _ τ Z₀ letter admissible M₀ h e w χ ζ Q raw
  obtain ⟨qG,p,κ,g,den,bound,hqG,hχ,hp,hζ,hQ,hqmul,hχmul,hwτ,hden,hbound,hall,hz₀⟩ := raw
  have hβ : 0 < ⌈X (m i)^3⌉₊ := by
    have hx : 0 < X (m i) := by
      unfold X Real.logb
      exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < m i by omega)))
        (Real.log_pos (by norm_num))
    exact Nat.ceil_pos.mpr (by positivity)
  let t : Fin j × β := (⟨0,by omega⟩,⟨0,hβ⟩)
  have hg : N ≤ Fintype.card G := by
    rw [Fintype.card_congr (Equiv.ofBijective _ (hqG t)), Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
    exact Nat.le_self_pow hd.ne' _
  obtain ⟨hb,hr,hside,hs,hwidth,_,_,hfrac⟩ := shape hg ⌈P*R^s⌉₊ le_rfl
  obtain ⟨hmass,herr⟩ := cost _ count ((2:ℝ)^(P*R^F)) ((2:ℝ)^(P*R^C₀)) ((2:ℝ)^(-P*R^T')) (by positivity) (by positivity) (by positivity)
    (le_refl ((2:ℝ)^(P*R^F))) (le_refl ((2:ℝ)^(P*R^C₀))) (le_refl ((2:ℝ)^(-P*R^T')))
  refine ⟨qG,p,κ,g,den,bound,Fintype.card G / ⌈R⌉₊^8,⌈P*R^s⌉₊, (2:ℝ)^(P*R^F),
    (2:ℝ)^(P*R^C₀), (2:ℝ)^(-P*R^T'), hqG,hχ,hp,hζ,hQ,hqmul,hχmul,hwτ,hden,
    hbound,hall,hb,hr,hside,hs,hwidth,by positivity,hmass,by positivity,by positivity,herr,?_⟩
  intro l hl f hf t
  obtain ⟨P',W,he,hsupp,hw,hZ,H,E,heq,hrank,hE⟩ := hz₀ l hl f hf t
  change max 2 K ≤ R at hR
  exact ⟨P',W,he,hsupp,hw,hZ,H,E,heq,hfrac (rank_fraction_scaled
    ((le_max_left _ _).trans hR) ((le_max_right _ _).trans hR) hrank),hE⟩

#print axioms localizeScaled
end Q484.ExtensionsFull

