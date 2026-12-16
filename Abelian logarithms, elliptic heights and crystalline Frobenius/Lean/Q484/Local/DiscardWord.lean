import Q484.Local.DeletedEval
import Q484.Local.LetterWord
import Q484.Tensor.Rank
namespace Q484.Local
open Q484.Arch Q484.Division NumberField IsDedekindDomain

variable {K F X I Y : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra K F] [Fintype Y] [DecidableEq Y] [DecidableEq I]

/-- The same row deletion is used at every occurrence of every letter at a fixed place. -/
theorem discardWord {l : ℕ} (S : Finset (Fin l → ℕ)) (idx : Y ≃ I × ↥S)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(primesOverFinset place (𝓞 F)))
    (bad : Finset I) (U : X → Matrix Y Y F) (B : ℝ) (hb : 0 ≤ B)
    (hu : ∀ w y, (idx y).1 ∉ bad → ∀ x,
      ‖algebraMap F (receiveField F p place v) (U w y x)‖ ≤ B) :
    ∃ V : X → Matrix Y Y F, ∀ w : List X,
      ((w.map U).prod - (w.map V).prod).rank ≤ w.length * (bad.card * S.card) ∧
      (∀ y x, ‖algebraMap F (receiveField F p place v) ((w.map V).prod y x)‖ ≤ B^w.length) ∧
      ∀ T : Matrix Y Y (receiveField F p place v), ∀ R : ℝ, 0 ≤ R →
        (∀ y x, ‖T y x‖ ≤ R) →
        ‖(((w.map V).prod.map (algebraMap F (receiveField F p place v))) * T).trace‖ ≤ B^w.length * R := by
  classical
  let V : X → Matrix Y Y F := fun a y x => if (idx y).1 ∈ bad then 0 else U a y x
  have hr (a : X) : (U a - V a).rank ≤ bad.card * S.card := by
    let C := (bad ×ˢ (Finset.univ (α := ↥S))).map idx.symm.toEmbedding
    have hc : C.card = bad.card * S.card := by simp [C]
    rw [← hc, ← Matrix.rank_transpose]
    apply offBox_rank
    intro y hy x
    have hn : (idx y).1 ∉ bad := fun h => hy (Finset.mem_map.mpr ⟨idx y,
      Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩,idx.symm_apply_apply y⟩)
    rw [Matrix.transpose_apply,Matrix.sub_apply]
    simp [V,hn]
  have hv (a : X) (y x : Y) :
      ‖algebraMap F (receiveField F p place v) (V a y x)‖ ≤ B := by
    by_cases hy : (idx y).1 ∈ bad
    · simpa [V,hy] using hb
    · simpa [V,hy] using hu a y hy x
  refine ⟨V,fun w => ?_⟩
  have joint : ((w.map U).prod - (w.map V).prod).rank ≤ w.length * (bad.card * S.card) ∧
      (∀ y x, ‖algebraMap F (receiveField F p place v) ((w.map V).prod y x)‖ ≤ B^w.length) := by
    induction w with
    | nil =>
      simp only [List.map_nil,List.prod_nil,List.length_nil,zero_mul,sub_self,Matrix.rank_zero,
        le_refl,true_and,pow_zero]
      intro y x
      rw [Matrix.one_apply]
      split <;> simp
    | cons a w ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons]
      constructor
      · rw [Nat.succ_mul,add_comm (w.length * _)]
        have split : U a * (w.map U).prod - V a * (w.map V).prod =
            (U a - V a) * (w.map U).prod + V a * ((w.map U).prod - (w.map V).prod) := by
          rw [sub_mul,mul_sub,sub_add_sub_cancel]
        rw [split]
        exact (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add
          ((Matrix.rank_mul_le_left _ _).trans (hr a)) ((Matrix.rank_mul_le_right _ _).trans ih.1))
      · intro y x
        rw [Matrix.mul_apply,map_sum,pow_succ']
        apply receiving_sum (receive_ultra F p place v) _ (by positivity)
        intro z
        rw [map_mul,norm_mul]
        exact mul_le_mul (hv a y z) (ih.2 z x) (norm_nonneg _) hb
  refine ⟨joint.1,joint.2,?_⟩
  intro T R hR hT
  rw [Matrix.trace]
  apply receiving_sum (receive_ultra F p place v) _ (by positivity)
  intro y
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.map_apply]
  apply receiving_sum (receive_ultra F p place v) _ (by positivity)
  intro x
  rw [norm_mul]
  exact mul_le_mul (joint.2 y x) (hT x y) (norm_nonneg _) (by positivity)

theorem discardRelativeRank {l : ℕ} [Fintype I] (S : Finset (Fin l → ℕ))
    (idx : Y ≃ I × ↥S) (bad : Finset I) (N C : ℕ)
    (hbad : bad.card * N^2 ≤ C * Nat.card I) (U V : X → Matrix Y Y F)
    (w : List X)
    (hr : ((w.map U).prod - (w.map V).prod).rank ≤ w.length * (bad.card * S.card)) :
    ((w.map U).prod - (w.map V).prod).rank * N^2 ≤ w.length * C * Fintype.card Y := by
  rw [Nat.card_eq_fintype_card] at hbad
  rw [Fintype.card_congr idx,Fintype.card_prod,Fintype.card_coe]
  calc
    _ ≤ w.length * (bad.card * S.card) * N^2 := Nat.mul_le_mul_right _ hr
    _ = w.length * (bad.card * N^2) * S.card := by ring
    _ ≤ w.length * (C * Fintype.card I) * S.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbad)
    _ = _ := by ring

end Q484.Local
