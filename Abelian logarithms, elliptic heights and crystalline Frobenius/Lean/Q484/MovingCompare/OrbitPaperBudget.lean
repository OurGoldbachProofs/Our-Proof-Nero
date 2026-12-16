import Q484.MovingCompare.PaperVolume
import Q484.MovingCompare.PadPair
import Q484.Tensor.ActualRank
import Q484.MovingCompare.RankFamily
namespace Q484.MovingCompare
open Q484.Compression Q484.Smooth Q484.Scales Q484.Tensor Q484.Stopping Filter Real

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem orbit_cap_rank {u X r cap : ℕ} {x : ℝ}
    (hu : 2 ≤ u) (hx : X ≤ 2^(u/2))
    (hr : r ≤ X / (2*u^500))
    (he : (waveIndices x).card * cap ≤ X / (4*u^500)) :
    ((r + (waveIndices x).card * (cap+cap) : ℕ) : ℝ) ≤ (X : ℝ) * ((u:ℝ)^500)⁻¹ := by
  have h := actualRank (A := X) (I := 1) (Y := 1) (n := 1)
    x (fun _ : Unit => cap) (fun _ => cap) hu (by simp : X ≤ X * 1 * 1)
    (by simpa using hx.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self u 2)))
    hr (fun _ => by simpa using he) (fun _ => by simpa using he)
  simpa only [one_mul,Nat.cast_one,mul_one] using h.2 ()

theorem eventual_orbit_letter_budget {m D : ℕ → ℕ} (scale : PaperScale m D) {d k : ℕ} (hd : 0 < d)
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
      ∀ a : ℕ, 0 < a → (Fin a ≃ sliceData H n N s) →
        LetterVolume (n*s) a U ((Nat.card (S' ⧸ T)*N^w*(∏ j,q j))^f)
          (tileRows idx (∏ j,q j)^f) H (r + (waveIndices x).card * (cap+cap)) := by
  have hk' : 0 < k := by omega
  filter_upwards [eventual_paper_volume scale hd hk hη,
    eventual_rank_family scale hk' (1+B₁*B₂) 0, eventual_rank_cap scale hk' d hη,
    ((U_top hk').comp scale.m_top).eventually (eventually_ge_atTop 2)] with i hp hfamily hr hu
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
  obtain ⟨hshift,hsmall,hmain,hword⟩ := hfamily e emb hba hh (Nat.mul_pos (pow_pos hd k) hf)
    (hX.trans_le hsize)
  refine ⟨hshift,hsmall,?_⟩
  intro a hd' data
  have hbound : (cap:ℝ)*smoothR (m i)^30 ≤ dim*(1+B₁*B₂)*(U:ℝ)^(0:ℝ) := by
    unfold dim
    rw [Real.rpow_zero,mul_one,hX]
    exact hcap
  have h := orbit_cap_rank hu (hX.trans_le hsize) hmain (hword cap hbound)
  apply hpass a _ hd' data
  exact h.trans (le_of_eq (congrArg (fun t : ℕ => (t:ℝ) * ((U:ℝ)^500)⁻¹) hX))

end Q484.MovingCompare
