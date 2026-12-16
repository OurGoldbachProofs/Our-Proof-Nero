import Q484.PositiveSection.LetterPassiveBoth
import Q484.TraceNext.PaperWidth
import Q484.Stopping.TargetPhysicalSplit
import Q484.Stopping.TargetRank19
import Q484.Smooth.GlobalShiftMainSplit

namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

theorem principalBad {x K : ℝ} {bad size rows : ℕ} (hx : 8 ≤ x) (hc : 2^22*K ≤ x)
    (hbad : (bad:ℝ) ≤ K*(x^30)⁻¹*size) (hr : rows ≤ ⌈x⌉₊^2) :
    (2 * ⌈x⌉₊^19) * (rows * bad) ≤ size := by
  have hp : 0 < x := by linarith
  have h1 : 1 ≤ x := by linarith
  have hu : (⌈x⌉₊:ℝ) ≤ 2*x := by linarith [Nat.ceil_lt_add_one hp.le]
  have hl : (bad:ℝ)*x^30 ≤ K*size := by
    rw [mul_right_comm K, ← div_eq_mul_inv] at hbad
    exact (le_div_iff₀ (by positivity : 0 < x^30)).mp hbad
  have h2 : (2:ℝ)*(⌈x⌉₊:ℝ)^21*bad ≤ size := by
    apply le_of_mul_le_mul_right _ (show 0 < x^9 by positivity)
    calc
      _ ≤ 2*(2*x)^21*bad*x^9 := by gcongr
      _ = 2^22*((bad:ℝ)*x^30) := by ring
      _ ≤ 2^22*(K*size) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 2^22*K*size := by ring
      _ ≤ x^9*size := mul_le_mul_of_nonneg_right
        (hc.trans (by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 9))) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ 2*⌈x⌉₊^19*(⌈x⌉₊^2*bad) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)
    _ = 2*⌈x⌉₊^21*bad := by ring
    _ ≤ _ := by exact_mod_cast h2

theorem principalRank (Λ A R G W : Type) [Fintype Λ] [Fintype A] [Fintype R]
    [DecidableEq R] [Fintype G] [Fintype W] {d J k N m : ℕ} {x C : ℝ} {bad : ℕ}
    (fr : W × (Fin k → Fin N) ≃ (R → JetIndex d J × G))
    (hx : 8 ≤ x) (hc : 2^22*C ≤ x) (hbad : (bad:ℝ) ≤ C*(x^30)⁻¹*Fintype.card (JetIndex d J × G))
    (hr : Fintype.card R ≤ ⌈x⌉₊^2) (hk : 0 < k)
    (hedge : (2 * ⌈x⌉₊^19) * (k*m) ≤ N) :
    let s := Fintype.card Λ * (Fintype.card A * (Fintype.card R *
      bad * Fintype.card (JetIndex d J × G) ^ (Fintype.card R - 1)))
    let edge := fun h => Fintype.card Λ * (Fintype.card A * (Fintype.card W * (N^(k-1)*h)))
    let X := Λ × ((A × (R → G)) × (R → JetIndex d J))
    ((s + edge (k*m) : ℕ):ℝ) / Fintype.card X ≤ (x^19)⁻¹ ∧
    ∀ u : Fin k → ℤ, (∀ i, (u i).natAbs ≤ m) →
      s + edge (∑ i, (u i).natAbs) ≤ s + edge (k*m) := by
  intro s edge X
  have hl : (2 * ⌈x⌉₊^19) * s ≤ Fintype.card X := by
    have h := target_lift_card Λ A R (JetIndex d J × G) Unit (s := bad)
      (by simp : bad ≤ bad * Fintype.card Unit) (principalBad hx hc hbad hr)
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_unit, one_mul, one_pow,
      mul_one, mul_pow] at h
    unfold s X
    simp only [Fintype.card_prod, Fintype.card_fun, mul_pow]
    exact h.trans_eq (by ring)
  have hc : Fintype.card X = Fintype.card Λ *
      ((Fintype.card A * N^k) * Fintype.card W) := by
    have hf := Fintype.card_congr fr
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,mul_pow] at hf
    unfold X
    simp only [Fintype.card_prod,Fintype.card_fun]
    calc
      _ = Fintype.card Λ * (Fintype.card A *
        (Fintype.card (JetIndex d J)^Fintype.card R * Fintype.card G^Fintype.card R)) := by ring
      _ = _ := by rw [← hf]; ring
  have he : (2 * ⌈x⌉₊^19) * edge (k*m) ≤ Fintype.card X := by
    rw [hc]
    exact target_edge_card _ _ _ k N (k*m) _ hedge hk
  constructor
  · have hn : ⌈x⌉₊^19 * (s + edge (k*m)) ≤ Fintype.card X := by
      rw [mul_add]
      rw [mul_assoc] at hl he
      omega
    have hp : 0 < x := by linarith
    by_cases hX : Fintype.card X = 0
    · rw [hX,Nat.cast_zero,div_zero]
      positivity
    have hX' : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX)
    rw [div_le_iff₀ hX',inv_mul_eq_div,le_div_iff₀ (by positivity : 0 < x^19),mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (Nat.le_ceil x) 19)
      (Nat.cast_nonneg (s + edge (k*m)))).trans (by exact_mod_cast hn)
  · intro u hu
    have hsum : ∑ i, (u i).natAbs ≤ k*m := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i))
    unfold edge
    gcongr

theorem principalTransport (Λ A R G W : Type) [Fintype Λ] [Fintype A] [Fintype R]
    [DecidableEq R] [Fintype G] [Fintype W] [DecidableEq G] [DecidableEq Λ] [DecidableEq A]
    {K : Type} [Field K] {d J k N m : ℕ} {x C : ℝ} {bad : ℕ}
    (fr : W × (Fin k → Fin N) ≃ (R → JetIndex d J × G))
    (hx : 8 ≤ x) (hc : 2^22*C ≤ x) (hbad : (bad:ℝ) ≤ C*(x^30)⁻¹*Fintype.card (JetIndex d J × G))
    (hr : Fintype.card R ≤ ⌈x⌉₊^2) (hk : 0 < k)
    (hedge : (2 * ⌈x⌉₊^19) * (k*m) ≤ N) :
    let s := Fintype.card Λ * (Fintype.card A * (Fintype.card R *
      bad * Fintype.card (JetIndex d J × G) ^ (Fintype.card R - 1)))
    let edge := fun h => Fintype.card Λ * (Fintype.card A * (Fintype.card W * (N^(k-1)*h)))
    let X := Λ × ((A × (R → G)) × (R → JetIndex d J))
    let r₂ := s + edge (k*m)
    (r₂:ℝ) / Fintype.card X ≤ (x^19)⁻¹ ∧
    ∀ (τ : K →+* ℂ) (u : Fin k → ℤ), (∀ i, (u i).natAbs ≤ m) →
    ∀ (U : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
      (Z : R → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
      (B ε : ℝ), 0 ≤ B → 0 ≤ ε →
    (∀ r i j, ‖Z r i j‖ ≤ B) →
    (∀ r, ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (U r).map τ = Z r + L + E ∧ L.rank ≤ bad ∧
      ∀ i j, ‖E i j‖ ≤ ε) →
    ∀ P : Matrix X X ℂ,
      (globalBlocks (fun _ : Λ => globalShiftJoint A Z) - P).rank ≤ edge (∑ i, (u i).natAbs) →
      ∃ L E : Matrix X X ℂ, (globalBlocks (fun _ : Λ => globalShiftJointField A U)).map τ =
        P + L + E ∧ L.rank ≤ r₂ ∧
      ∀ i j, ‖E i j‖ ≤ (Fintype.card R : ℝ) * ε * (B + ε)^(Fintype.card R - 1) := by
  intro s edge X r₂
  obtain ⟨budget,bound⟩ := principalRank Λ A R G W fr hx hc hbad hr hk hedge
  refine ⟨budget,?_⟩
  intro τ u hu U Z B ε hB hε hz h P hP
  obtain ⟨L,E,he,hL,hE⟩ := globalShift_main_split (Λ := Λ) A τ U Z hB hε hz h P hP
  exact ⟨L,E,he,hL.trans (bound u hu),hE⟩

open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper
open scoped Classical NumberField
noncomputable section

set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {β κ G K : Type} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    {N d k m r : ℕ} [NeZero N]



variable (M : Fin k → Matrix (Fin d) (Fin d) ℂ) (h : (Fin k → Fin d) → ℂ)
    (e : (Fin k → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N)) (coord : Fin m ≃ ↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) × κ)
    (idx : Fin r ≃ Fin k × β × Fin d) (p : Fin m)





open Q484.PositiveSection

theorem principalMask {α β σ K G : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    {d N : ℕ} [NeZero N] (τ : K →+* ℂ) (full : Finset σ) (m L J : ℕ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K)
    (E : Matrix ↥(allSelections α (β × Fin d)) σ ℂ) (hv : ∀ c j, τ (v c j) = E c j)
    (ζ : K) (hζ : ζ ^ N = 1) (M : α × β → Matrix (Fin d) (Fin d) ℂ)
    (q : α × β → G → Fin d → ZMod N)
    (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (f : α × β → JetIndex d J × G) {B : ℝ}
    {bound : ℝ} (hbnd : 0 ≤ bound) (hE : ∀ c j, ‖E c j‖ ≤ bound) (hB : 0 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (i j : RetainedBox full m L) :
    let T := L + full.card * (m-1)
    ‖globalJetIdeal τ full m L J E ζ M q l f i j‖ ≤
      (T:ℝ) * (1 + Fintype.card σ * (Fintype.card ↥(allSelections α (β × Fin d)) *
        (1 + d * (B * (N + (N:ℝ) * J))) ^ Fintype.card (α × β) * bound)) ^ T := by
  intro T
  let z := fun r => simplexNode (M r) (q r (f r).2) (f r).1
  let y := fun r => q r (f r).2
  let b := (d:ℝ) * (B * (N + (N:ℝ) * J))
  have hb : 0 ≤ b := by unfold b; positivity
  have hz (r : α × β) (p : Fin d) : ‖z r p‖ ≤ b :=
    simplexNode_bound _ _ _ (hM r) p
  have hu : ‖τ ζ‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne N)).mp
    rw [← norm_pow, ← map_pow, hζ, map_one, norm_one, one_pow]
  have h1 : ‖Complex.exp (globalSymbol τ v ζ l z y).1‖ ≤ 1 := by
    rw [globalSymbol_exp τ v ζ hζ, map_pow, norm_pow, hu, one_pow]
  have h2 (p : σ) : ‖globalDirection τ v z p‖ ≤
      Fintype.card ↥(allSelections α (β × Fin d)) * (1+b)^Fintype.card (α × β) * bound := by
    rw [globalDirection_word, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _c : ↥(allSelections α (β × Fin d)), (1+b)^Fintype.card (α × β) * bound := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, hv, multiJetWord_prod, norm_prod]
        refine mul_le_mul ?_ (hE c p) (norm_nonneg _) (by positivity)
        calc
          _ ≤ ∏ _r : α × β, (1+b) := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
            intro r _
            cases pattern c r with
            | none => simpa using (le_add_of_nonneg_right hb : (1:ℝ) ≤ 1+b)
            | some a => simpa using (hz r a).trans (le_add_of_nonneg_left zero_le_one)
          _ = _ := by simp
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  rw [globalJetIdeal_phase τ full m L J v E hv ζ M q l f (globalSymbol τ v ζ l z y)
    (globalSymbol_exp τ v ζ hζ l z y).symm rfl]
  have h := phaseAction_bound full m L (globalSymbol τ v ζ l z y) h1 h2 i j
  rw [max_eq_right (by positivity)] at h
  simpa only [one_mul, T, b] using h


theorem principalRight (τ : K →+* ℂ) (hd : 0 < d) (m₀ L J : ℕ)
    (v : (↥(allSelections (Fin k) (β × Fin d))) → ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)) → K) (hv : ∀ c j, τ (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (q a))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ a, Function.Injective (χ a))
    (D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ a i j, ‖M a i j‖ ≤ B)
    (hD : ∀ a i j, ‖D a i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (hJ : 0 < J) {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁)
    (s : Finset (Fin k))
    {c₀ : ℕ} {bound : ℝ} (hbnd : 0 ≤ bound)
    (hdv : ∀ i j, (c₀:K) * v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ bound)
    (hz : ζ ^ N = 1) {z : ℝ} (hz₁ : 1 ≤ z)
    (hcost : ∀ f : ℕ, f ≤ (J^d*N^d)^Fintype.card (Fin k × β) →
      (f:ℝ)*(Real.exp ((J:ℝ)*H)^Fintype.card (Fin k × β) * simplexLoss d J B^Fintype.card (Fin k × β)) ≤ z)
    (hmask : let T := L+((collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β))).card*(m₀-1)
      (T:ℝ)*(1+(Fintype.card ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)):ℝ)*
        (Fintype.card (↥(allSelections (Fin k) (β × Fin d)))*(Real.exp H)^Fintype.card (Fin k × β)*bound))^T ≤ z) :
    let a := -((-1 : ℤ)^(k-s.card))
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let fr := globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let Z := fun y : (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) => globalJet (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L J (fun i j => (a:K) * v i j) χ (ζ ^ a) q y.val
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D a.1) (q a))
    let u := coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    let x := (Fintype.card (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × ((Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) × (Fin k × β → JetIndex d J × G))) : ℝ)
    ∀ i j, ‖(passiveTransport E₀ E₁ (globalPassiveCore fr row col U) *
      selectionAlphabet N Finset.univ u (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W) (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) (Sum.inr s) *
      passiveTransport E₁ E₀ (globalPassiveCore fr row col V.transpose).transpose) i j‖ ≤ x*((x*(z*z))*z) := by
  intro a W fr Z rows E₀ E₁ U V u
  have hroot : (ζ ^ a) ^ N = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz, one_zpow]
  have hnorm : ‖(a:ℂ)‖ = 1 := by simp [a]
  intro x i j
  have hc := hcost 1 (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hJ) (one_le_pow₀ (NeZero.pos N))))
  rw [Nat.cast_one,one_mul] at hc
  have hz₀ := zero_le_one.trans hz₁
  refine le_trans (letterPassiveProduct τ hd (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L J (fun i j => (a:K) * v i j) χ hχ
    (ζ ^ a) hroot (fun a => M a.1) (fun a => D a.1) q (fun a => hDM a.1) hB
    (fun a => hM a.1) (fun a => hD a.1) hH hr ((a:ℂ) • (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h))) ?_ c₀ ?_
    (bound := bound) hbnd ?_ _ hJ (targetGridLabels e S β) fr orb row col Finset.univ u s ?_ z hz₀ ?_ i j) ?_
  · intro c j
    simp [hv, Matrix.smul_apply]
  · intro i j
    rw [mul_left_comm]
    simpa only [zsmul_eq_mul] using (integralClosure ℤ K).toSubring.zsmul_mem (hdv i j) a
  · intro ψ i j
    rw [map_mul,map_intCast,norm_mul,hnorm,one_mul]
    exact hall ψ i j
  · exact globalCoupling_uniform M h e S coord idx p τ m₀ L J v hv ζ hζ q hq s
  · intro y i' j'
    have he : ∀ c j, τ ((a:K)*v c j) = ((a:ℂ) • (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h))) c j := by
      intros
      simp [hv,Matrix.smul_apply]
    have he' : ∀ c j, ‖((a:ℂ) • (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h))) c j‖ ≤ bound := by
      intro c j
      rw [← he, map_mul, map_intCast,norm_mul,hnorm,one_mul]
      exact hall τ c j
    refine (principalMask τ (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L J (fun i j => (a:K)*v i j) ((a:ℂ) • (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h))) he
      (ζ^a) hroot (fun a => M a.1) q y.1.val y.2 hbnd he' (zero_le_one.trans hB)
      (fun a => hM a.1) i' j').trans ?_
    refine le_trans ?_ hmask
    gcongr
  · let b := Real.exp ((J:ℝ)*H)^Fintype.card (Fin k × β)
    let c := simplexLoss d J B^Fintype.card (Fin k × β)
    change x*((x*(b*z))*c) ≤ x*((x*(z*z))*z)
    have hx : 0 ≤ x := Nat.cast_nonneg _
    calc
      _ = (x*x*z)*(b*c) := by ring
      _ ≤ (x*x*z)*(z*z) := mul_le_mul_of_nonneg_left
        (hc.trans (le_mul_of_one_le_left hz₀ hz₁)) (by positivity)
      _ = _ := by ring


theorem principalBoth (τ : K →+* ℂ) (hd : 0 < d) (m₀ L J : ℕ)
    (v : (↥(allSelections (Fin k) (β × Fin d))) → ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)) → K) (hv : ∀ c j, τ (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (q a))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ a, Function.Injective (χ a))
    (D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ a i j, ‖M a i j‖ ≤ B)
    (hD : ∀ a i j, ‖D a i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (hJ : 0 < J) {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁)
    {c₀ : ℕ} {bound : ℝ} (hbnd : 0 ≤ bound)
    (hdv : ∀ i j, (c₀:K) * v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ bound)
    (hz : ζ ^ N = 1) {z : ℝ} (hz₁ : 1 ≤ z)
    (hcost : ∀ f : ℕ, f ≤ (J^d*N^d)^Fintype.card (Fin k × β) →
      (f:ℝ)*(Real.exp ((J:ℝ)*H)^Fintype.card (Fin k × β) * simplexLoss d J B^Fintype.card (Fin k × β)) ≤ z)
    (hmask : let T := L+((collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β))).card*(m₀-1)
      (T:ℝ)*(1+(Fintype.card ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)):ℝ)*
        (Fintype.card (↥(allSelections (Fin k) (β × Fin d)))*(Real.exp H)^Fintype.card (Fin k × β)*bound))^T ≤ z) :
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let fr := globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D a.1) (q a))
    let u := coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    let x := (Fintype.card (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × ((Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) × (Fin k × β → JetIndex d J × G))) : ℝ)
    ∀ l i j, ‖(passiveTransport E₀ E₁ (globalPassiveCore fr row col U) *
      selectionAlphabet N Finset.univ u (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W) (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore fr row col V.transpose).transpose) i j‖ ≤ max z (x*((x*(z*z))*z)) := by
  intro W fr rows E₀ E₁ U V u x l i j
  cases l with
  | inl f =>
    exact (letterPassiveLeft M h e S coord idx p τ hd m₀ L J q hq χ hχ D hDM hB hM hD hH hr
      orb row col f hcost i j).trans (le_max_left _ _)
  | inr s =>
    exact (principalRight M h e S coord idx p τ hd m₀ L J v hv ζ hζ q hq χ hχ D hDM hB hM hD
      hH hr hJ orb row col s hbnd hdv hall hz hz₁ hcost hmask i j).trans (le_max_right _ _)


theorem principalShift (τ : K →+* ℂ) (m₀ L J : ℕ)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (q a))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ a, Function.Injective (χ a))
    (D : Fin k → Matrix (Fin d) (Fin d) ℂ)
    {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁)
    {x B₀ ε δ C : ℝ} {bad : ℕ} (hx : 8 ≤ x)
    (hc : 2^22*C ≤ x) (hb : (bad:ℝ) ≤ C*(x^30)⁻¹*Fintype.card (JetIndex d J × G))
    (hn : Fintype.card (Fin k × β) ≤ ⌈x⌉₊^2) (hk : 0 < k)
    (hedge : (2 * ⌈x⌉₊^19) * (k*m₀) ≤ N)
    (hB : 0 ≤ B₀) (hε : 0 ≤ ε)
    (hδ : (Fintype.card (Fin k × β):ℝ) * ε * (B₀+ε)^(Fintype.card (Fin k × β)-1) ≤ δ)
    (hqmul : ∀ r a c, q r (a*c) = q r a + q r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c) :
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let fr := globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D a.1) (q a))
    let u := coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    let X := (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) × ((RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    let n := Fintype.card (Fin k × β)
    let r₂ := Fintype.card (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) * (Fintype.card (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) * (n *
      bad * Fintype.card (JetIndex d J × G) ^ (n - 1))) +
      Fintype.card (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) * (Fintype.card (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) * (Fintype.card W * (N^(k-1)*(k*m₀))))
    (r₂:ℝ) / Fintype.card X ≤ (x^19)⁻¹ ∧
    (U * V = 1 → ∀ (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m₀) →
      let Z := globalShiftIdeal τ J χ q hq (fun a => M a.1) idx (activeShift (activeEmbedding idx (targetGridKey e coord p)) z)
      (∀ a i j, ‖Z a i j‖ ≤ B₀) →
      ∀ T : Fin k × β → Matrix (JetIndex d J × G) (JetIndex d J × G) K,
      (∀ a, ∃ L E' : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
        (T a).map τ = Z a + L + E' ∧ L.rank ≤ bad ∧
          ∀ i j, ‖E' i j‖ ≤ ε) →
      ∃ L' E' : Matrix X X ℂ,
        (globalBlocks (fun _ : (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) => globalShiftJointField (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) T)).map τ =
        passiveTransport E₀ E₁ (globalPassiveCore fr row col U) *
        selectionAlphabet N Finset.univ u (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W) (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) (Sum.inl z) *
        passiveTransport E₁ E₀ (globalPassiveCore fr row col V.transpose).transpose + L' + E' ∧
        L'.rank ≤ r₂ ∧ ∀ i j, ‖E' i j‖ ≤ δ) := by
  intro W fr rows E₀ E₁ U V u X n r₂
  obtain ⟨budget,run⟩ := principalTransport (K:=K) (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)
    (Fin k × β) G W fr hx hc hb hn hk hedge
  refine ⟨budget,?_⟩
  intro huv z hz Z hZ T hT
  have h := globalShiftUniform_ideal (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) τ J χ q hq (fun a => M a.1)
    idx (activeEmbedding idx (targetGridKey e coord p)) z hqmul hχmul V huv
  have hr := globalShift_main_transport (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L (targetGridLabels e S β) fr orb row col
    U V Finset.univ u z Z h
  obtain ⟨L',E',eq,hL,hE⟩ := run τ z hz T Z B₀ ε hB hε hZ hT _ hr
  exact ⟨L',E',eq,hL,fun i j => (hE i j).trans hδ⟩


theorem principalPhase (τ : K →+* ℂ) (hd : 0 < d) (m₀ L J : ℕ)
    (v : (↥(allSelections (Fin k) (β × Fin d))) → ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)) → K) (hv : ∀ c j, τ (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (q a))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ a, Function.Injective (χ a))
    (D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ a i j, ‖M a i j‖ ≤ B)
    (hD : ∀ a i j, ‖D a i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (hJ : 0 < J) {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁)
    (s : Finset (Fin k))
    {c₀ : ℕ} {bound : ℝ} (hbnd : 0 ≤ bound)
    (hdv : ∀ i j, (c₀:K) * v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ bound)
    (hz : ζ ^ N = 1) :
    let a := -((-1 : ℤ)^(k-s.card))
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let fr := globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let Z := fun y : (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) => globalJet (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L J (fun i j => (a:K) * v i j) χ (ζ ^ a) q y.val
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D a.1) (q a))
    let u := coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    J * ((globalBlocks Z).map τ - passiveTransport E₀ E₁ (globalPassiveCore fr row col U) *
      selectionAlphabet N Finset.univ u (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W) (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) (Sum.inr s) *
      passiveTransport E₁ E₀ (globalPassiveCore fr row col V.transpose).transpose).rank ≤
      Fintype.card (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) * (Fintype.card (Fin k × β) * d * (L + ((collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β))).card * (m₀-1)) * Fintype.card
        ((RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) := by
  intro a W fr Z rows E₀ E₁ U V u
  have hroot : (ζ ^ a) ^ N = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz, one_zpow]
  have hnorm : ‖(a:ℂ)‖ = 1 := by simp [a]
  refine globalPhysicalPassive τ hd (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L J (fun i j => (a:K) * v i j) χ hχ
    (ζ ^ a) hroot (fun a => M a.1) (fun a => D a.1) q (fun a => hDM a.1) hB
    (fun a => hM a.1) (fun a => hD a.1) hH hr ((a:ℂ) • (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h))) ?_ c₀ ?_
    (bound := bound) hbnd ?_ _ hJ (targetGridLabels e S β) fr orb row col Finset.univ u s ?_
  · intro c j
    simp [hv, Matrix.smul_apply]
  · intro i j
    rw [mul_left_comm]
    simpa only [zsmul_eq_mul] using (integralClosure ℤ K).toSubring.zsmul_mem (hdv i j) a
  · intro ψ i j
    rw [map_mul,map_intCast,norm_mul,hnorm,one_mul]
    exact hall ψ i j
  · exact globalCoupling_uniform M h e S coord idx p τ m₀ L J v hv ζ hζ q hq s


theorem principalSplit (τ : K →+* ℂ) (hd : 0 < d) (m₀ L J : ℕ)
    (v : (↥(allSelections (Fin k) (β × Fin d))) → ((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) ⊕ (Fin k → β)) → K) (hv : ∀ c j, τ (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
    (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (q a))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ a, Function.Injective (χ a))
    (D : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, D a * M a = 1)
    {B H : ℝ} (hB' : 1 ≤ B) (hM : ∀ a i j, ‖M a i j‖ ≤ B)
    (hD : ∀ a i j, ‖D a i j‖ ≤ B) (hH : 0 ≤ H)
    (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (hJ : 0 < J) {P₁ Y₁ : Type} [DecidableEq P₁] [Fintype Y₁] [DecidableEq Y₁]
    {H₁ : ℕ}
    (orb : RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (↥(collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) → Multiplicative S) ≃ P₁ × Y₁)
    (row : (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × (Fin k × β → JetIndex d J × G)) × P₁ ≃ Fin H₁)
    (col : (Fin k → Fin N) × ((((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × ((Fin k × β → JetIndex d J) ×
      (Fin (r-k) → Fin N))) × P₁) ≃ Fin H₁)

    {c₀ : ℕ} {bound : ℝ} (hbnd : 0 ≤ bound)
    (hdv : ∀ i j, (c₀:K) * v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ bound)
    (hz : ζ ^ N = 1) (hm : 0 < m)
    {x B₀ ε δ C : ℝ} {bad : ℕ} (hx : 8 ≤ x)
    (hc : 2^22*C ≤ x) (hb : (bad:ℝ) ≤ C*(x^30)⁻¹*Fintype.card (JetIndex d J × G))
    (hn : Fintype.card (Fin k × β) ≤ ⌈x⌉₊^2) (hk : 0 < k)
    (hedge : (2 * ⌈x⌉₊^19) * (k*m₀) ≤ N)
    (hB : 0 ≤ B₀) (hε : 0 ≤ ε)
    (hδ : (Fintype.card (Fin k × β):ℝ) * ε * (B₀+ε)^(Fintype.card (Fin k × β)-1) ≤ δ)
    (hqmul : ∀ r a c, q r (a*c) = q r a + q r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (hδ₀ : 0 ≤ δ)
    (hbig : 4*⌈x⌉₊^19*Fintype.card (Fin k × β)*d*(L + ((collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β))).card*(m₀-1)) ≤ J)
    {I : Type} (active : I → Fin m) :
    let W := (Fin k × β → JetIndex d J) × (Fin (r-k) → Fin N)
    let fr := fun p => globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    let rows := multiJointRows (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) (Fin k × β) G d J
    let E₀ := ((Equiv.refl (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N))))).prodCongr rows).trans (globalPassiveRow (targetGridLabels e S β) orb row)
    let E₁ := passiveEquiv (spectatorEquiv orb (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)) col
    let U := jointMatrix (fun a => simplexSampleU τ (χ a) J (M a.1) (q a))
    let V := jointMatrix (fun a => simplexSampleD τ (χ a) J (D a.1) (q a))
    let u := fun p => coordinatePhase (gridCoefficient (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (globalDirectionValue M h e coord) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p)
    let X := (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) × ((RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J))
    let ideal := fun t l => passiveTransport E₀ E₁ (globalPassiveCore (fr (active t)) row col U) *
      selectionAlphabet N Finset.univ (u (active t)) (spectatorAction (((↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) → ZMod N) × W)
        (labelAction (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L)) l *
      passiveTransport E₁ E₀ (globalPassiveCore (fr (active t)) row col V.transpose).transpose

    ∀ Z : I → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Matrix X X K,
    (∀ t (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m₀) →
      let Z₀ := globalShiftIdeal τ J χ q hq (fun a => M a.1) idx
        (activeShift (activeEmbedding idx (targetGridKey e coord (active t))) z)
      (∀ a i j, ‖Z₀ a i j‖ ≤ B₀) ∧
      ∃ T : Fin k × β → Matrix (JetIndex d J × G) (JetIndex d J × G) K,
       Z t (.inl z) = globalBlocks (fun _ : (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) => globalShiftJointField (RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L) T) ∧
       ∀ a, ∃ L E' : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
        (T a).map τ = Z₀ a + L + E' ∧ L.rank ≤ bad ∧
          ∀ i j, ‖E' i j‖ ≤ ε) →
    (∀ t (s : Finset (Fin k)), let a := -((-1:ℤ)^(k-s.card))
      Z t (.inr s) = globalBlocks (fun y : (Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) =>
        globalJet (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L J (fun i j => (a:K) * v i j) χ (ζ ^ a) q y.val)) →
    ∃ r₂ : ℕ, (r₂:ℝ) / Fintype.card X ≤ (x^19)⁻¹ ∧
      ∀ t l, boundedLetter m₀ l → ∃ L' E' : Matrix X X ℂ,
        (Z t l).map τ = ideal t l + L' + E' ∧ L'.rank ≤ r₂ ∧ ∀ i j, ‖E' i j‖ ≤ δ := by
  intro W fr rows E₀ E₁ U V u X ideal Z hl hright
  have huv : U * V = 1 := globalJointInverse τ J χ hχ (fun a => M a.1) (fun a => D a.1) q (fun a => hDM a.1)
  have run := fun p => principalShift M h e S coord idx p τ m₀ L J q hq χ hχ D
    orb row col hx hc hb hn hk hedge hB hε hδ hqmul hχmul
  refine target_letter_common19 (by linarith : 1 ≤ x) hδ₀ hJ (run ⟨0,hm⟩).1 hbig
    (fun t l => (Z t l).map τ) ideal ?_ ?_
  · intro t z hz'
    obtain ⟨hZ,T,eq,hT⟩ := hl t z hz'
    rw [eq]
    exact (run (active t)).2 huv z hz' hZ T hT
  · intro t s
    rw [hright t s]
    have h' := principalPhase M h e S coord idx (active t) τ hd m₀ L J v hv ζ hζ
      q hq χ hχ D hDM hB' hM hD hH hr hJ orb row col s hbnd hdv hall hz
    change _ ≤ _ * Fintype.card ((Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin k → Fin d) → ZMod N)))) × ((RetainedBox (collapsedFull (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)) (Fin k → β)) m₀ L × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
    exact h'.trans_eq (by simp only [Fintype.card_prod]; ring)

end

open Q484.Scales Q484.TraceNext Filter

private theorem principalBigAux (m n d f : ℕ) (hm : 0 < m)
    (hr : 1 ≤ smoothR m) (hn : 12*2^19*(n:ℝ)*d ≤ smoothR m) (hf : (f:ℝ) ≤ smoothR m) :
    let x := smoothR m
    let J := ⌈(m:ℝ)*x^20⌉₊
    4*⌈x⌉₊^19*n*d*(J+f*(m-1)) ≤ jetOrder m := by
  intro x J
  have hx1 : 1 ≤ x := hr
  have hx0 : 0 < x := by linarith
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hJ : (J:ℝ) ≤ (m:ℝ)*x^20+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)*x^20)).le
  have hx20 : x ≤ x^20 := by
    simpa only [pow_one] using pow_le_pow_right₀ hx1 (by decide : 1 ≤ 20)
  have hf' : (f:ℝ)*((m-1:ℕ):ℝ) ≤ x^20*m :=
    mul_le_mul (hf.trans hx20) (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity) (by positivity)
  have hJ' : (J:ℝ)+(f:ℝ)*((m-1:ℕ):ℝ) ≤ 3*((m:ℝ)*x^20) := by
    linarith only [hJ,hf',one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hx1 (n:=20))]
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ 4*(2*x)^19*n*d*(3*((m:ℝ)*x^20)) := by
      have hc : (⌈x⌉₊:ℝ) ≤ 2*x := by linarith [Nat.ceil_lt_add_one hx0.le]
      gcongr
    _ = (12*2^19*(n:ℝ)*d) * ((m:ℝ)*x^39) := by ring
    _ ≤ x * ((m:ℝ)*x^39) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (m:ℝ)*x^40 := by ring
    _ ≤ _ := Nat.le_ceil _

theorem principalBig {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) (k d : ℕ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let β := Fin ⌈X m^3⌉₊
    let P := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let F := collapsedFull P (Fin k → β)
    let J := ⌈(m:ℝ)*smoothR m^20⌉₊
    4*⌈smoothR m⌉₊^19*Fintype.card (Fin k × β)*d*(J+F.card*(m-1)) ≤ jetOrder m := by
  filter_upwards [paperWidthCards scale k d, paperWidthCards scale 1 (12*2^19*k*d),
    scale.m_top.eventually (eventually_gt_atTop 0),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i hf hn hm hr
  intro m β P F J
  refine principalBigAux m _ d F.card hm hr ?_ hf.1
  have h := hn.2.2.1
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, one_mul, β] at h ⊢
  convert h using 1
  ring

end Q484.CompareFull





