import Q484.MovingCompare.ChainJet
import Q484.Tensor.OrbitCompression
import Q484.Compression.CorrectionBounds
import Q484.Smooth.EntryRound

namespace Q484.MovingCompare
open Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private theorem jetMul {X Y Z : Type} [Fintype X] (A : Matrix Y X ℂ)
    (B : Matrix X Z ℂ) {a b : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ a)
    (hb : ∀ i j, ‖B i j‖ ≤ b) (i : Y) (j : Z) :
    ‖(A * B) i j‖ ≤ Fintype.card X * (a*b) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have h (x : X) : ‖A i x * B x j‖ ≤ a * b := by
    rw [norm_mul]
    exact mul_le_mul (ha i x) (hb x j) (norm_nonneg _) ((norm_nonneg _).trans (ha i x))
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (f := fun x => ‖A i x * B x j‖) (g := fun _ => a*b) (fun x _ => h x)

private theorem jetListCost {L : Type} (f g : L → ℕ) (h : ∀ l, f l ≤ g l) (w : List L) :
    (w.map f).sum ≤ (w.map g).sum := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih => exact Nat.add_le_add (h a) ih

theorem jetOrbit {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {s d ρ : ℕ} {L S X H A I : Type}
    [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Nonempty I]
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K)
    (letters : L → Matrix X X K) (terms : S → List (K × List L))
    (corr : S → Matrix X X K) (word : (Fin s → Fin 2) → List S)
    (out : Matrix (ChainEnd s d) X K) (input : Matrix X (ChainEnd s d) K)
    (ideal : L → Matrix X X ℂ) (r cost : L → ℕ)
    (B₀ δ R P C T loss precision : ℝ)
    (hB : 1 ≤ B₀ + δ) (hd : 0 ≤ δ) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (sel : ∀ l, ∃ W : Matrix X X ℂ, (ideal l - W).rank ≤ r l ∧
      ∀ j k, ‖W j k - orbitEmbedding τ g (letters l j k)‖ ≤ δ)
    (hb : ∀ l j k, ‖orbitEmbedding τ g (letters l j k)‖ ≤ B₀)
    (hT : ∀ a j k, ‖orbitEmbedding τ g (corr a j k)‖ ≤ T)
    (hR : P * (B₀ + δ) + T ≤ R)
    (ho : ∀ a b, ‖orbitEmbedding τ g (out a b)‖ ≤ R)
    (hi : ∀ a b, ‖orbitEmbedding τ g (input a b)‖ ≤ R)
    (hs : ∀ a, stationCost (Fintype.card X) (B₀ + δ)
      ((terms a).map fun c => (orbitEmbedding τ g c.1, c.2)) ≤ P)
    (hw : ∀ w, (Fintype.card X : ℝ) * R *
      ((Fintype.card X : ℝ) ^ (word w).length * ((word w).length + 1 : ℕ) *
        R ^ (word w).length) * P ≤ C)
    (hcost : (Fintype.card (Entry s d) : ℝ) * C ≤ (2 : ℝ) ^ loss)
    (hprec : δ * (2 : ℝ)^loss ≤ (2 : ℝ)^(-precision))
    (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ)
    (hip : p * i = 1) (M : L → A → Matrix H H ℂ)
    (grid : ∀ l, (i * ideal l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank ≤ cost l)
    (label : (Fin s → Fin 2) → ℕ → S)
    (hword : ∀ w, word w = (List.range s).reverse.map (label w))
    {U V E : ℝ} (hU : ∀ x y, ‖i x y‖ ≤ U) (hV : ∀ x y, ‖p x y‖ ≤ V) :
    let σ := (orbitEmbedding τ g).toRingHom
    let coeff := fun a => (terms a).map fun c => (σ c.1,c.2)
    let main := fun z => repeatedBlock I (Matrix.blockDiagonal
      (fun a => station (fun l => M l a) (coeff z)))
    let D := (Fintype.card X : ℝ)^2 * U * R * V + E
    (∀ a x y, ‖main a x y‖ ≤ E) → 0 ≤ D →
    (∀ a, ((corr a).map σ).rank +
      (((coeff a).map fun t => if t.2.isEmpty then
        Fintype.card ((H × A) × I) - Fintype.card X else 0).sum +
        ((coeff a).map fun t => (t.2.map fun l => r l + cost l).sum).sum) ≤ ρ) →
    ∃ model : Entry s d → ℂ,
      Nonempty (ChainData τ g (fieldArray letters terms corr word out input) model precision) ∧
      JetRound model label (Fintype.card A) ρ I H ((Fintype.card X : ℝ) * (R * V))
        ((Fintype.card X : ℝ) * (U * R)) D E := by
  classical
  intro σ coeff main D hmain hD hr
  choose W hW he using sel
  have approx (l x y) : entryApprox (B₀+δ) (δ+0+0)
      (orbitEmbedding τ g (letters l x y)) (W l x y) := by
    rw [add_zero,add_zero]
    exact entryApprox_of_round (hb l x y) ((norm_sub_rev _ _).le.trans (he l x y)) le_rfl
  let data := fieldModel τ g letters terms corr word out input W i p hip M
    (B₀+δ) R P C T δ 0 0 loss precision hB (by simpa using hd) hp hc approx
    hT hR ho hi hs hw hcost (by simpa using hprec)
  let F' := fun a => station W (coeff a) + (corr a).map σ
  let Z := fun a => i * F' a * p - main a
  have hF : ∀ a x y, ‖F' a x y‖ ≤ R := data.hv
  have hz (a) : (Z a).rank ≤ ρ := by
    have h := station_compression i p hip W M (coeff a) ((corr a).map σ)
    rw [rank_projection_sub_one i p hip] at h
    refine h.trans (le_trans (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl ?_)) (hr a))
    exact jetListCost _ _ (fun t => jetListCost _ _ (fun l =>
      (compressed_perturb i p (ideal l) (W l) _).trans
        (Nat.add_le_add (hW l) (grid l))) t.2) (coeff a)
  have bound (a) : ∀ x y, ‖Z a x y‖ ≤ D :=
    correction_entry_bound i (F' a) p (main a) hU (hF a) hV (hmain a)
  refine ⟨orbitSlice F' word (out.map σ) (input.map σ),⟨data⟩,?_⟩
  have eq : orbitSlice (fun a => main a + Z a) word (out.map σ * p) (i * input.map σ) =
      orbitSlice F' word (out.map σ) (input.map σ) := by
    have cancel (a) : main a + Z a = i * F' a * p := by unfold Z; abel
    simp only [cancel]
    funext k
    let j := sliceIndex s d k
    exact congrArg (fun m : Matrix (ChainEnd s d) (ChainEnd s d) ℂ =>
      m j.2.1 j.2.2) (padded_chain i p hip F' (word j.1) (out.map σ) (input.map σ))
  rw [← eq]
  exact jetRound_of_repeated (fun z a => station (fun l => M l a) (coeff z))
    Z word _ _ label hword (jetMul (out.map σ) p ho hV) (jetMul i (input.map σ) hU hi)
    hD bound hz hmain

end Q484.MovingCompare
