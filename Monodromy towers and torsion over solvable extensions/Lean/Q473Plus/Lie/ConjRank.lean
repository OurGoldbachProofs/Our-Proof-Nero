import Q473Plus.Lie.Multiplicity

namespace Q473Plus.Lie.Nearby
open Matrix
variable {I J F : Type} [Field F] [Fintype I]

theorem conj_no_rank_one [DecidableEq I] (P Q : Matrix I I F) (inv : Q * P = 1)
    (S : Set (Matrix I I F))
    (noRankOne : ∀ u v : I → F, vecMulVec u v ∈ S → vecMulVec u v = 0) :
    ∀ u v : I → F, vecMulVec u v ∈ (fun X => P * X * Q) '' S → vecMulVec u v = 0 := by
  rintro u v ⟨X,hX,he⟩
  have hx : X = vecMulVec (Q *ᵥ u) (v ᵥ* P) := by
    have h := congrArg (fun Y : Matrix I I F => Q * Y * P) he
    change Q * (P * X * Q) * P = Q * vecMulVec u v * P at h
    rw [← Matrix.mul_assoc Q,← Matrix.mul_assoc Q,inv,one_mul,
      Matrix.mul_assoc X Q P,inv,mul_one,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul] at h
    exact h
  have hz : X = 0 := hx.trans (noRankOne _ _ (hx ▸ hX))
  change P * X * Q = vecMulVec u v at he
  rw [← he,hz,mul_zero,zero_mul]

variable [Fintype J]

theorem conj_sum_smul (P Q : Matrix I I F) (X : J → Matrix I I F) (c : J → F) :
    P * (∑ j, c j • X j) * Q = ∑ j, c j • (P * X j * Q) := by
  rw [Finset.mul_sum,Finset.sum_mul]
  simp only [mul_smul_comm,smul_mul_assoc]

theorem conj_sum_mem (P Q : Matrix I I F) (S : Submodule F (Matrix I I F))
    (X : J → Matrix I I F) (hX : ∀ j, X j ∈ S) (c : J → F) :
    (∑ j, c j • (P * X j * Q)) ∈ (fun X => P * X * Q) '' (S : Set (Matrix I I F)) :=
  ⟨∑ j, c j • X j,S.sum_mem fun j _ => S.smul_mem _ (hX j),conj_sum_smul P Q X c⟩

theorem conj_sum_vecMulVec (P Q : Matrix I I F) (S : Submodule F (Matrix I I F))
    (X : J → Matrix I I F) (hX : ∀ j, X j ∈ S) (v : J → I → F) (w : I → F)
    (he : ∀ j, P * X j * Q = vecMulVec (v j) w) (c : J → F) :
    vecMulVec (∑ j, c j • v j) w ∈ (fun X => P * X * Q) '' (S : Set (Matrix I I F)) := by
  have eq : vecMulVec (∑ j, c j • v j) w = ∑ j, c j • (P * X j * Q) := by
    apply Matrix.ext
    intro a b
    simp only [he,Matrix.sum_apply,Matrix.smul_apply,vecMulVec,of_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
  rw [eq]
  exact conj_sum_mem P Q S X hX c

theorem conj_span_vecMulVec_zero [DecidableEq I] (P Q : Matrix I I F) (inv : Q * P = 1)
    (S : Submodule F (Matrix I I F))
    (noRankOne : ∀ u v : I → F, vecMulVec u v ∈ S → vecMulVec u v = 0)
    (X : J → Matrix I I F) (hX : ∀ j, X j ∈ S) (v : J → I → F) (w : I → F)
    (he : ∀ j, P * X j * Q = vecMulVec (v j) w)
    (u : I → F) (hu : u ∈ Submodule.span F (Set.range v)) (hne : u ≠ 0) : w = 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hu
  have hz := conj_no_rank_one P Q inv (S : Set (Matrix I I F)) noRankOne _ _
    (conj_sum_vecMulVec P Q S X hX v w he c)
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  funext b
  have h : (∑ j, c j • v j) a * w b = 0 :=
    congrArg (fun Y : Matrix I I F => Y a b) hz
  exact (mul_eq_zero.mp h).resolve_left ha

end Q473Plus.Lie.Nearby
