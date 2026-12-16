import Mathlib

namespace Q484.Crystal

theorem trace_period_vector {G : Type*} [AddCommGroup G]
    (N : ℕ) (pos : 0 < N) (Λ : AddSubgroup ℂ) (η : Λ →+ ℂ) (z : G → ℂ)
    (add : ∀ P Q, N • P = 0 → N • Q = 0 → z P + z Q - z (P+Q) ∈ Λ) :
    ∃ t : G → ℂ, (∀ P, N • P = 0 →
      ∃ w : Λ, w.val = N • z P ∧ (N : ℂ) * t P = η w) ∧
      ∀ P Q, N • P = 0 → N • Q = 0 →
        ∃ w : Λ, z P + z Q = z (P+Q) + w.val ∧ t P + t Q = t (P+Q) + η w := by
  classical
  have zero : z 0 ∈ Λ := by
    have e := add 0 0 (nsmul_zero _) (nsmul_zero _)
    simpa using e
  have mem (P : G) (hp : N • P = 0) : N • z P ∈ Λ := by
    have aux (n : ℕ) : n • z P - z (n • P) ∈ Λ := by
      induction n with
      | zero => simpa using Λ.neg_mem zero
      | succ n ih =>
        have ht : N • n • P = 0 := by
          rw [← mul_nsmul,Nat.mul_comm n N,mul_nsmul,hp,nsmul_zero]
        have h := Λ.add_mem ih (add (n • P) P ht hp)
        rw [succ_nsmul,succ_nsmul]
        convert h using 1
        abel
    have h := aux N
    rw [hp] at h
    simpa using Λ.add_mem h zero
  let w : G → Λ := fun P => if h : N • P = 0 then ⟨N • z P,mem P h⟩ else 0
  have hw (P : G) (hp : N • P = 0) : (w P).val = N • z P := by simp [w,hp]
  let t := fun P => η (w P) / (N : ℂ)
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  have ht (P : G) : (N : ℂ) * t P = η (w P) := mul_div_cancel₀ _ hn
  refine ⟨t,fun P hp => ⟨w P,hw P hp,ht P⟩,?_⟩
  intro P Q hp hq
  let u : Λ := ⟨z P + z Q - z (P+Q),add P Q hp hq⟩
  have hu : z P + z Q = z (P+Q) + u.val := by
    change _ = z (P+Q) + (z P + z Q - z (P+Q))
    abel
  have e : w P + w Q = w (P+Q) + N • u := by
    apply Subtype.ext
    change (w P).val + (w Q).val = (w (P+Q)).val + N • u.val
    rw [hw P hp,hw Q hq,hw (P+Q) (by rw [nsmul_add,hp,hq,add_zero]),← nsmul_add,
      hu,nsmul_add]
  refine ⟨u,hu,?_⟩
  apply mul_left_cancel₀ hn
  rw [mul_add,mul_add,ht,ht,ht,← map_add,e,map_add,map_nsmul,nsmul_eq_mul]

end Q484.Crystal
