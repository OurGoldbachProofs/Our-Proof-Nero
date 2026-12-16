import Q484.MovingCompare.PaperWord
import Q484.MovingCompare.PadPair
import Q484.MovingCompare.WordPaper
import Q484.MovingCompare.RankFamily
namespace Q484.MovingCompare
open Q484.Compression Q484.Smooth Q484.Scales Q484.Tensor Q484.Stopping Filter Real

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem eventual_letter_budget {m D : ℕ → ℕ} (scale : PaperScale m D) {d k : ℕ} (hd : 0 < d)
    (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η) (B₁ B₂ : ℝ) (hb₁ : 0 ≤ B₁) (hb₂ : 0 ≤ B₂) :
    ∀ᶠ i in atTop, let L := ⌈(X (m i))^3⌉₊
    let f := L^k
    let b := d^k
    let s := gridS k (m i)
    let H := passiveSize (m i) d k
    0 < f ∧ f ≤ auxU k (m i) ∧ 0 < b*f*s ∧ 0 < H ∧
    H*(m i ^ k)^(b*f) ≤ 2^(auxU k (m i)/2) ∧
    2^s*(b*f)*2*(auxU k (m i))^300 ≤ 2^s*((m i)^k/2^s) ∧
    ∀ [NeZero (m i ^ k)] {G : Type} (S : AddSubgroup ((Fin k → Fin d) → ZMod (m i ^ k)))
      (g : G → (Matrix (Fin d) (Fin d) (ZMod (m i ^ k)))ˣ)
      (direction : Fin d → ℂ) (γ : G), S.index = m i → boxed (m := m i) S g direction (D i) η γ →
    ∃ W : Submodule ℚ ((Fin k → Fin d) → ℚ), ∃ z ∈ complexSpace W,
      ‖(WithLp.toLp 2 (fun j : Fin k → Fin d => ∏ r, direction (j r)) :
        EuclideanSpace ℂ (Fin k → Fin d)) - z‖ <
        2 * (2 : ℝ) ^ (-2 * ((m i : ℝ) * (D i : ℝ) ^ (2 * exponent d k))) ∧
    let idx := (relabelGroup (g γ) S ⊔
      (lattice W).toAddSubgroup.map (reduceIntegral (m i ^ k))).index
    ∃ w : ℕ, 0 < w ∧ ∃ v : Module.Basis (Fin w) ℤ (lattice W),
      (D i:ℝ) ^ (η + 2 * exponent d k * k * w) * (∏ j, ‖(v j).val‖) ≤ idx ∧
      let q := sideMultiplier (fun j => ‖(v j).val‖) (D i) (2 * exponent d k * k) η
      (∀ j, 0 < q j) ∧ ((∏ j, q j : ℕ) : ℝ) / idx ≤
        (2 : ℝ)^w * exp (-(η/2 * log (D i))) ∧
      (∏ j, q j) * f * 2 * (auxU k (m i))^300 ≤ idx ∧
      (w:ℝ)*log 2 + log f + log 2 + (300:ℕ)*log (auxU k (m i)) ≤ η/2 * log (D i) ∧
      let S' := relabelGroup (g γ) S
      let u := latticeMap (m i ^ k) v
      let T := (S' ⊓ u.range).comap S'.subtype
      m i * Nat.card (S'.comap u) = idx * (m i ^ k)^Fintype.card (Fin w) ∧
      Nat.card (S' ⧸ T) * (idx * (m i ^ k)^w) = (m i ^ k)^b ∧
      (∃ r : ((Fin k → Fin d) → ZMod (m i ^ k)) →+ (Fin w → ZMod (m i ^ k)),
        Function.LeftInverse r u ∧ ∃ e : S ≃ (S' ⧸ T) × (S'.comap u), ∀ x : S,
        r (tensorRelabel k (g γ) x.val) = r (cosetRep T (e x).1).val + (e x).2.val) ∧
      let N := m i ^ k
      let n := b*f
      let U := auxU k (m i)
      let x := gridY (m i)
      let dim₀ := H*N^n
      let pad := (Nat.card (S' ⧸ T)*N^w*(∏ j,q j))^f * tileRows idx (∏ j,q j)^f * H - dim₀
      ∃ cap : ℕ,
      (∀ {Ξ : Type} (word : List Ξ) (model cost : Ξ → ℕ),
        (∀ a ∈ word, (model a:ℝ) * smoothR (m i)^31 ≤ dim₀ * B₁) →
        (∀ a ∈ word, (cost a:ℝ) * smoothR (m i)^31 ≤ dim₀ * B₁) →
        (word.length:ℝ) ≤ B₂ * smoothR (m i) →
        (word.map model).sum ≤ cap ∧ ((if word.isEmpty then pad else 0) + (word.map cost).sum) ≤ cap) ∧
      ∀ {X₀ F₀ Y : Type} [Fintype X₀] [DecidableEq X₀] [Fintype F₀] [DecidableEq F₀]
        [Fintype Y] [DecidableEq Y], (X₀ ≃ Fin H × Y) → ((Fin n → Fin N) ↪ F₀) →
      ∀ {A : Matrix Y F₀ ℂ} {B : Matrix F₀ Y ℂ}, B*A = 1 → Fintype.card X₀ = H*N^n →
      let dim := (Fintype.card X₀:ℝ)
      let ρ := dim / smoothR (m i)^10
      let r := coordinateRank H n N s x ρ
      (∀ t : Fin (n*s) × Bool, H * ((8*(1/x)*N+4*(2:ℝ)^(waveBit t)) *
        (N:ℝ)^(n-1)) + (waveIndices x).card * ρ ≤ r) ∧ r ≤ 2^U ∧
      ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
        [Algebra F K] [IsScalarTower ℚ F K] {Ξ : Type} {τ : K →ₐ[ℚ] ℂ}
        {g' : K ≃ₐ[F] K} {Z : Ξ → Matrix X₀ X₀ K} {digits : Fin (n*s) × Bool → ℤ → List Ξ}
        {bits k' a : ℕ} {B₀ T₀ R₀ precision : ℝ}
        (z' : ShiftWord τ g' x Z digits bits r B₀ T₀ R₀ precision k' a),
        0 < a → (Fin a ≃ sliceData H n N s) →
        Fintype.card z'.A = ((Nat.card (S' ⧸ T)*N^w*(∏ j,q j))^f) →
        Fintype.card z'.I = tileRows idx (∏ j,q j)^f → Fintype.card z'.H = H →
        z'.q ≤ cap → z'.w ≤ cap →
        LetterVolume (n*s) a U (Fintype.card z'.A) (Fintype.card z'.I)
          (Fintype.card z'.H) z'.orbit.ρ := by
  have hk' : 0 < k := by omega
  filter_upwards [eventual_paper_word scale hd hk hη (1+B₁*B₂) 0,
    eventual_rank_cap scale hk' d hη] with i hp hr
  intro L f b s H
  obtain ⟨hf,hfu,hpos,hh,hsize,hgrid,hevent⟩ := hp
  refine ⟨hf,hfu,hpos,hh,hsize,hgrid,?_⟩
  intro nz G S g direction γ hm he
  obtain ⟨W,z,hz,ha,w,hw,v,hbudget,hq,hq',htile,hlog,hcard,hfreq,hcoord,hpass⟩ :=
    hevent S g direction γ hm he
  refine ⟨W,z,hz,ha,w,hw,v,hbudget,hq,hq',htile,hlog,hcard,hfreq,hcoord,?_⟩
  intro N n U x dim₀ pad
  obtain ⟨cap,hcap,hall⟩ := hr (H := H) v
    (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite) hf hfu hfreq hq' B₁ B₂ hb₁ hb₂
  refine ⟨cap,hall,?_⟩
  intro X₀ F₀ Y _ _ _ _ _ _ e emb A B hba hX dim ρ r
  obtain ⟨hshift,hsmall,hword⟩ := hpass e emb hba hX
  refine ⟨hshift,hsmall,?_⟩
  intro K F _ _ _ _ _ _ Ξ τ g' Z digits bits k' a B₀ T₀ R₀ precision z' hd' data hA hI hH he' hf'
  have hbound (j : ℕ) (hj : j ≤ cap) :
      (j:ℝ)*smoothR (m i)^30 ≤ dim*(1+B₁*B₂)*(U:ℝ)^(0:ℝ) := by
    unfold dim
    rw [Real.rpow_zero,mul_one,hX]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (pow_nonneg (smoothR_pos _).le _)).trans hcap
  exact hword z' hd' data hA hI hH (hbound _ he') (hbound _ hf')

end Q484.MovingCompare
