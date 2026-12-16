import Q484.Readout.JetConvolution

namespace Q484.Signed
open Q484.Readout

variable {d : ℕ} {K : Type} [Field K]

noncomputable def cmJetMatrix (S : Finset (Fin d → ℕ)) (a : (Fin d → ℕ) → K) :
    Matrix ↥S ↥S K :=
  Matrix.of fun r s => if s.val ≤ r.val then a (r.val - s.val) else 0

theorem cmJetMatrix_zero (S : Finset (Fin d → ℕ)) :
    cmJetMatrix S (0 : (Fin d → ℕ) → K) = 0 := by
  ext r s
  simp [cmJetMatrix]

theorem cmJetMatrix_one (S : Finset (Fin d → ℕ)) :
    cmJetMatrix S (fun i => if i = 0 then (1 : K) else 0) = 1 := by
  ext r s
  simp only [cmJetMatrix,Matrix.of_apply,Matrix.one_apply]
  by_cases h : r = s
  · subst s
    simp
  rw [ite_eq_right h]
  split_ifs with hs he
  · exact False.elim (h (Subtype.ext (le_antisymm (tsub_eq_zero_iff_le.mp he) hs)))
  all_goals rfl

theorem cmJetMatrix_add (S : Finset (Fin d → ℕ)) (a b : (Fin d → ℕ) → K) :
    cmJetMatrix S (a + b) = cmJetMatrix S a + cmJetMatrix S b := by
  ext r s
  by_cases h : s ≤ r <;> simp [cmJetMatrix,h]

theorem cmJetMatrix_smul (S : Finset (Fin d → ℕ)) (c : K) (a : (Fin d → ℕ) → K) :
    cmJetMatrix S (c • a) = c • cmJetMatrix S a := by
  ext r s
  by_cases h : s ≤ r <;> simp [cmJetMatrix,h]

theorem cmJetMatrix_mul (S : Finset (Fin d → ℕ))
    (hS : ∀ i ∈ S, ∀ j, j ≤ i → j ∈ S) (a b : (Fin d → ℕ) → K) :
    cmJetMatrix S (jetConvolution a b) = cmJetMatrix S a * cmJetMatrix S b := by
  letI : Finset.HasAntidiagonal (Fin d → ℕ) := Q484.Readout.jetAntidiagonal
  ext r s
  simp only [cmJetMatrix,Matrix.of_apply,Matrix.mul_apply]
  by_cases sr : s.val ≤ r.val
  · rw [ite_eq_left sr,jetConvolution]
    symm
    let T := Finset.univ.filter fun m : ↥S => m.val ≤ r.val ∧ s.val ≤ m.val
    refine Eq.trans (Finset.sum_subset (show T ⊆ Finset.univ from Finset.subset_univ T) ?_).symm ?_
    · intro m _ hm
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      by_cases h : m.val ≤ r.val
      · rw [ite_eq_right (show ¬ s.val ≤ m.val from fun e => hm ⟨h,e⟩),mul_zero]
      · rw [ite_eq_right h,zero_mul]
    refine Finset.sum_bij (fun m _ => (r.val-m.val,m.val-s.val)) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨mr,sm⟩ := (Finset.mem_filter.mp hm).2
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      change (r.val - m.val) + (m.val - s.val) = r.val - s.val
      calc
        _ = ((r.val - m.val) + (m.val - s.val) + s.val) - s.val :=
          (add_tsub_cancel_right _ _).symm
        _ = r.val - s.val := by
          rw [add_assoc,tsub_add_cancel_of_le sm,tsub_add_cancel_of_le mr]
    · intro m hm n hn e
      have sm := (Finset.mem_filter.mp hm).2.2
      have sn := (Finset.mem_filter.mp hn).2.2
      apply Subtype.ext
      exact (tsub_add_cancel_of_le sm).symm.trans
        ((congrArg (fun a => a + s.val) (congrArg Prod.snd e)).trans (tsub_add_cancel_of_le sn))
    · rintro ⟨u,v⟩ h
      have eq : u + v = r.val - s.val := Finset.HasAntidiagonal.mem_antidiagonal.mp h
      have mr : v + s.val ≤ r.val := by
        rw [← tsub_add_cancel_of_le sr, ← eq]
        exact add_le_add_left (show v ≤ u + v from le_add_self) _
      refine ⟨⟨v+s.val,hS _ r.property _ mr⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,mr,le_add_self⟩,?_⟩
      apply Prod.ext
      · change r.val - (v+s.val) = u
        calc
          _ = (u + (v+s.val)) - (v+s.val) := by
            rw [← add_assoc,eq,tsub_add_cancel_of_le sr]
          _ = u := add_tsub_cancel_right _ _
      · exact add_tsub_cancel_right _ _
    · intro m hm
      obtain ⟨mr,sm⟩ := (Finset.mem_filter.mp hm).2
      rw [ite_eq_left mr,ite_eq_left sm]
  · rw [ite_eq_right sr]
    symm
    apply Finset.sum_eq_zero
    intro m _
    by_cases h : m.val ≤ r.val
    · rw [ite_eq_right (show ¬ s.val ≤ m.val from fun e => sr (e.trans h)),mul_zero]
    · rw [ite_eq_right h,zero_mul]

end Q484.Signed


