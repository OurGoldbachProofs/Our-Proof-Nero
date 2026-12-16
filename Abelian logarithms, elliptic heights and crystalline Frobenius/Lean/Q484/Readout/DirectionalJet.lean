import Mathlib

namespace Q484.Readout
open Filter Topology

variable {R : Type*} {d n : ℕ}

def wordDeriv (D : Fin d → R → R) : {n : ℕ} → (Fin n → Fin d) → R → R
  | 0, _, s => s
  | _ + 1, a, s => wordDeriv D (Fin.tail a) (D (a 0) s)

@[simp] theorem wordDeriv_cons (D : Fin d → R → R) (i : Fin d)
    (a : Fin n → Fin d) (s : R) :
    wordDeriv D (Fin.cons i a) s = wordDeriv D a (D i s) := by
  rw [wordDeriv, Fin.tail_cons, Fin.cons_zero]

@[simp] theorem wordDeriv_snoc (D : Fin d → R → R) (a : Fin n → Fin d)
    (i : Fin d) (s : R) :
    wordDeriv D (Fin.snoc a i) s = D i (wordDeriv D a s) := by
  induction n generalizing s with
  | zero => simp [wordDeriv, Fin.snoc_zero]
  | succ n ih =>
    obtain ⟨j, b, rfl⟩ := Fin.exists_cons a
    rw [← Fin.cons_snoc_eq_snoc_cons, wordDeriv_cons, wordDeriv_cons, ih]

theorem directionalJet_eventually (f : R → (Fin d → ℂ) → ℂ) (D : Fin d → R → R)
    (z : Fin d → ℂ) (h : ∀ s, ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt (fun u : ℂ => f s (u • z))
      (∑ i, z i * f (D i s) (t • z)) t) (n : ℕ) (s : R) :
    iteratedDeriv n (fun u : ℂ => f s (u • z)) =ᶠ[𝓝 (0 : ℂ)]
      fun t => ∑ a : Fin n → Fin d, f (wordDeriv D a s) (t • z) * ∏ j, z (a j) := by
  induction n with
  | zero =>
    filter_upwards with t
    simp [wordDeriv, Fintype.sum_unique]
  | succ n ih =>
    have hall : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a : Fin n → Fin d,
        HasDerivAt (fun u : ℂ => f (wordDeriv D a s) (u • z))
          (∑ i, z i * f (D i (wordDeriv D a s)) (t • z)) t :=
      eventually_all.mpr fun a => h (wordDeriv D a s)
    rw [iteratedDeriv_succ]
    apply ih.deriv.trans
    filter_upwards [hall] with t ht
    have hd : HasDerivAt
        (fun u : ℂ => ∑ a : Fin n → Fin d, f (wordDeriv D a s) (u • z) * ∏ j, z (a j))
        (∑ a : Fin n → Fin d, (∑ i, z i * f (D i (wordDeriv D a s)) (t • z)) *
          ∏ j, z (a j)) t :=
      HasDerivAt.fun_sum fun a _ => (ht a).mul_const _
    refine hd.deriv.trans ?_
    let e := Fin.snocEquiv (fun _ : Fin (n+1) => Fin d)
    rw [← e.sum_comp (fun a => f (wordDeriv D a s) (t • z) * ∏ j, z (a j)),
      Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [e, Fin.snocEquiv_apply, wordDeriv_snoc, Fin.prod_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last]
    ring

theorem directionalJet (f : R → (Fin d → ℂ) → ℂ) (D : Fin d → R → R)
    (z : Fin d → ℂ) (h : ∀ s, ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt (fun u : ℂ => f s (u • z))
      (∑ i, z i * f (D i s) (t • z)) t) (n : ℕ) (s : R) :
    iteratedDeriv n (fun u : ℂ => f s (u • z)) 0 =
      ∑ a : Fin n → Fin d, f (wordDeriv D a s) 0 * ∏ j, z (a j) := by
  simpa only [zero_smul] using (directionalJet_eventually f D z h n s).eq_of_nhds

end Q484.Readout

