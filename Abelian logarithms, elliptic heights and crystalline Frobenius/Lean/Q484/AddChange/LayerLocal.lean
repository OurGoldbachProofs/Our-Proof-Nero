import Q484.AddChange.LayerIdeal
import Q484.AddChange.LayerArch
import Q484.AddChange.LinearLocal
import Q484.Local.WaveJet

namespace Q484.AddChange
open Q484.Local Q484.Mixed Q484.Smooth Q484.Tensor Q484.Arch NumberField
open scoped NumberField
set_option maxHeartbeats 2200000

theorem layerLocal {L I V X T : Type} [Field L] [NumberField L] [DecidableEq I]
    {n d m₀ s₀ : ℕ} (y : ℝ) (J N A R : ℕ) (hN : 0 < N)
    (S : Finset (Fin d → ℕ)) (hS : ∀ k ∈ S, (∑ j, k j) ≤ J)
    (B : I → X → (Fin n → ℕ) → L)
    (jet : (Fin (m₀*s₀) × Bool) → ℤ → I → (Fin d → ℕ) → MvPolynomial V L)
    (D : I → Ideal (𝓞 L)) (P : Ideal (𝓞 L))
    (H : I → InfinitePlace L → ℝ) (G : InfinitePlace L → ℝ)
    (hb : ∀ i x, ∀ k : Fin n → ℕ, (∑ j, k j) ≤ A → IdealClears (D i) (B i x k))
    (ha : ∀ i (v : InfinitePlace L) x, ∀ k : Fin n → ℕ, (∑ j, k j) ≤ A → ‖v.embedding (B i x k)‖ ≤ Real.exp (H i v))
    (he : ∀ i (u : waveDomain m₀ s₀ y) (k : Fin d → ℕ), (∑ j, k j) ≤ J → ∀ e,
      ∃ (s : Finset T) (f g : T → L), s.card ≤ R ∧
        (∀ t ∈ s, ∃ x, ∃ j h : ℕ, j ≤ N ∧ h ≤ A ∧
          ∃ a, (layerPolynomial (B i x) ((j : L) / N) h).coeff a = f t) ∧
        (∀ t ∈ s, IdealClears P (g t)) ∧
        (∀ (v : InfinitePlace L) t, t ∈ s → ‖v.embedding (g t)‖ ≤ Real.exp (G v)) ∧
        (∑ t ∈ s, f t * g t) = (jet u.1.1 u.1.2 i k).coeff e) :
    let raw := fun q z => polyGridJet S (jet q z)
    let den := fun i => (D i * Ideal.span {(N : 𝓞 L)} ^ A) * P
    let bound := fun i v => H i v + G v + Real.log ((R : ℝ) + 1)
    (∀ i (u : waveDomain m₀ s₀ y) k r e,
      IdealClears (den i) ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff e)) ∧
    (∀ i (v : InfinitePlace L) (u : waveDomain m₀ s₀ y) k r e,
      ‖v.embedding ((raw u.1.1 u.1.2 (i,k) (i,r)).coeff e)‖ ≤ Real.exp (bound i v)) := by
  intro raw den bound
  have step (i : I) (u : waveDomain m₀ s₀ y) (k r : ↥S) (e : V →₀ ℕ) :
      let z := (raw u.1.1 u.1.2 (i,k) (i,r)).coeff e
      IdealClears (den i) z ∧ ∀ v : InfinitePlace L, ‖v.embedding z‖ ≤ Real.exp (bound i v) := by
    simp only [raw,polyGridJet,Matrix.of_apply,ite_true]
    by_cases h : r.val ≤ k.val
    · rw [if_pos h]
      have hk : (∑ j, (k.val - r.val) j) ≤ J :=
        (Finset.sum_le_sum (fun j _ => Nat.sub_le (k.val j) (r.val j))).trans (hS _ k.property)
      obtain ⟨s,f,g,hs,hf,hg,hg',hz⟩ := he i u _ hk e
      rw [← hz]
      constructor
      · refine linearLocal_clears s f g ?_ hg
        intro t ht
        obtain ⟨x,j,l,_,hl,a,heq⟩ := hf t ht
        rw [← heq]
        exact layerIdeal (B i x) (D i) A N hN (hb i x) j l a hl
      · intro v
        refine linearLocal_arch s f g v.embedding (H := H i v) ?_ (hg' v) hs
        intro t ht
        obtain ⟨x,j,l,hj,hl,a,heq⟩ := hf t ht
        rw [← heq]
        exact layerArch (B i x) v.embedding (H i v) A N hN (ha i v x) j l a hj hl
    · rw [if_neg h, MvPolynomial.coeff_zero]
      exact ⟨fun _ _ => ⟨0,by simp⟩,fun v => by simpa using (Real.exp_pos (bound i v)).le⟩
  exact ⟨fun i u k r e => (step i u k r e).1,
    fun i v u k r e => (step i u k r e).2 v⟩

end Q484.AddChange
