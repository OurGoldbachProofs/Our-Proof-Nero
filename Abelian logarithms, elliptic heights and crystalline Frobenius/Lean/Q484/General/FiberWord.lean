import Q484.Upper.OrbitFiber
import Q484.Smooth.ChainError
import Q484.Tensor.Rank

namespace Q484.General
open Q484.Upper Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
variable {K Ξ X : Type} [Field K] [Fintype X] [DecidableEq X]

private theorem word_bound (Z : Ξ → Matrix X X K) (ψ : K →+* ℂ)
    (U : Ξ → Matrix X X ℂ) (w : List Ξ) (r : ℕ) (B α : ℝ)
    (hB : 1 ≤ B) (ha : 0 ≤ α)
    (h : ∀ j ∈ w, ∃ L : Matrix X X ℂ, L.rank ≤ r ∧
      ∀ u v, entryApprox B (B*α) (((Z j).map ψ - L) u v) (U j u v)) :
    ∃ L : Matrix X X ℂ, L.rank ≤ w.length * r ∧
      ∀ u v, entryApprox ((Fintype.card X * B)^w.length)
        (w.length * (Fintype.card X * B)^w.length * α)
        (((w.map Z).prod.map ψ - L) u v) ((w.map U).prod u v) := by
  induction w with
  | nil =>
    refine ⟨0, by simp, ?_⟩
    intro u v
    by_cases he : u = v <;> simp [entryApprox, Matrix.one_apply, he]
  | cons j w ih =>
    obtain ⟨L,hL,hl⟩ := h j (by simp)
    obtain ⟨D,hD,hd⟩ := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    let R := (Z j).map ψ - L
    let T := (w.map Z).prod.map ψ
    refine ⟨L * T + R * D, ?_, ?_⟩
    · rw [List.length_cons, Nat.succ_mul, Nat.add_comm (w.length * r)]
      exact (rankSumBound _ _).trans (Nat.add_le_add
        ((Matrix.rank_mul_le_left _ _).trans hL) ((Matrix.rank_mul_le_right _ _).trans hD))
    intro u v
    have he : ((Z j) * (w.map Z).prod).map ψ - (L * T + R * D) = R * (T-D) := by
      have hm : ((Z j) * (w.map Z).prod).map ψ = (Z j).map ψ * T := by
        ext a b
        simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, T]
      rw [hm, Matrix.mul_sub, show R * T = (Z j).map ψ * T - L * T from Matrix.sub_mul _ _ _]
      abel
    simp only [List.map_cons, List.prod_cons, List.length_cons, he, Matrix.mul_apply]
    have hh := entryApprox.sum (fun l => (hl u l).mul (hd l v))
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, pow_succ]
    convert hh using 1 <;> ring

theorem fiber_word {m₂ k₁ s : ℕ}
    (Z : Ξ → Matrix X X K) (ψ : K →+* ℂ)
    (encode : Fin s × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (Y A I : Type) [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]
    (U r₁ : ℕ) (x bound B₁ b₁ α B : ℝ)
    (fiber : OrbitFiber (m₂ := m₂) Z ψ encode Y A I U r₁ x bound B₁ b₁ α)
    (hB : 1 ≤ B) (ha : 0 ≤ α) (hb : b₁ + α ≤ B) :
    let n := k₁ * (3 * 2^k₁)
    ∃ (U₀ : Ξ → Matrix X X ℂ) (M : Ξ → A → Matrix Y Y ℂ)
      (i : Matrix ((Y × A) × I) X ℂ) (p : Matrix X ((Y × A) × I) ℂ)
      (err fee : ℕ),
      p * i = 1 ∧ (∀ a b, ‖i a b‖ ≤ bound) ∧ (∀ a b, ‖p a b‖ ≤ bound) ∧
      (∀ j a u v, ‖M j a u v‖ ≤ B₁) ∧
      n * (err + fee) ≤ 2^(U^2) ∧
      ((r₁ + (waveIndices x).card * (n * (err + fee)) : ℕ):ℝ) ≤
        (Fintype.card A:ℝ)*Fintype.card I*Fintype.card Y*((U:ℝ)^500)⁻¹ ∧
      ∀ w : List Ξ, w ≠ [] →
        (∀ j ∈ w, ∃ t l, boundedLetter m₂ l ∧ encode t l = j) →
        (i * (w.map U₀).prod * p - repeatedBlock I
          (Matrix.blockDiagonal (fun a => (w.map fun l => M l a).prod))).rank ≤ w.length * fee ∧
        (∀ u v, ‖(w.map U₀).prod u v‖ ≤ (Fintype.card X * B)^w.length) ∧
        ∃ L E : Matrix X X ℂ, (w.map Z).prod.map ψ = (w.map U₀).prod + L + E ∧
          L.rank ≤ w.length * err ∧
          ∀ u v, ‖E u v‖ ≤ w.length * (Fintype.card X * B)^w.length * α := by
  intro n
  obtain ⟨U₀,M,cost,rankCost,err,fee,approx,⟨i,p,hpi,hi,hp,words⟩,
    hM,charge,hn,ht⟩ := fiber
  refine ⟨U₀,M,i,p,err,fee,hpi,hi,hp,hM,hn,ht,?_⟩
  intro w hne allowed
  have hw := word_bound Z ψ U₀ w err B α hB ha
  have hh : ∀ j ∈ w, ∃ L : Matrix X X ℂ, L.rank ≤ err ∧
      ∀ u v, entryApprox B (B*α) (((Z j).map ψ - L) u v) (U₀ j u v) := by
    intro j hj
    obtain ⟨t,l,hl,rfl⟩ := allowed j hj
    obtain ⟨L,E,he,hr,hu,hE⟩ := approx t l hl
    refine ⟨L,hr.trans (charge t l hl).1,?_⟩
    intro u v
    rw [he, add_right_comm, add_sub_cancel_right, Matrix.add_apply]
    exact ⟨(norm_add_le _ _).trans ((add_le_add (hu u v) (hE u v)).trans hb),
      (hu u v).trans (by linarith), by rw [add_sub_cancel_left]; exact (hE u v).trans (le_mul_of_one_le_left ha hB)⟩
  obtain ⟨L,hL,happ⟩ := hw hh
  refine ⟨(words w).trans ?_, fun u v => (happ u v).2.1, L,
    (w.map Z).prod.map ψ - L - (w.map U₀).prod, by abel, hL, ?_⟩
  · have hem : w.isEmpty = false := by cases w with
      | nil => exact (hne rfl).elim
      | cons => rfl
    rw [hem, if_neg (by decide), zero_add]
    clear hh hw happ hL hne hem
    induction w with
    | nil => simp
    | cons j w ih =>
      obtain ⟨t,l,hl,he⟩ := allowed j (by simp)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (w.length * fee), ← he]
      exact Nat.add_le_add (charge t l hl).2 (ih fun a h => allowed a (List.mem_cons_of_mem _ h))
  · intro u v
    rw [Matrix.sub_apply]
    exact (happ u v).2.2

end Q484.General
