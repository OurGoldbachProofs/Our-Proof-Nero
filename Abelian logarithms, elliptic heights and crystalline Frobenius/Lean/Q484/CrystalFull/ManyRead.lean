import Q484.CrystalFull.ManyFinite
namespace Q484.CrystalFull
open Q484.JointCrystal MvPolynomial
noncomputable section
variable {σ : Type}

abbrev Letter (σ : Type) := Slots (Option σ)
abbrev Words (σ : Type) (h : ℕ) := Fin (2*h) → Letter σ

def pairEntry (F : Frame ℂ) (A : σ → Frame ℂ) (i : Letter σ) : ℂ :=
  (i.1.elim F A) i.2.1 i.2.2

def pairColumn (h : ℕ) (F : Frame ℂ) (A : σ → Frame ℂ) (w : Words σ h) : ℂ :=
  ∏ j, pairEntry F A (w j)

abbrev Form (σ : Type) (h : ℕ) := (Words σ h → ℂ) →ₗ[ℂ] ℂ

def addPair {h : ℕ} (u v : Letter σ) (L : Form σ h) : Form σ (h+1) where
  toFun x := L (fun w => x (Fin.cons u (Fin.cons v w)))
  map_add' := by
    intro x y
    exact L.map_add (fun w => x (Fin.cons u (Fin.cons v w)))
      (fun w => y (Fin.cons u (Fin.cons v w)))
  map_smul' := by
    intro a x
    exact L.map_smul a (fun w => x (Fin.cons u (Fin.cons v w)))

theorem addPair_apply {h : ℕ} (u v : Letter σ) (L : Form σ h)
    (F : Frame ℂ) (A : σ → Frame ℂ) :
    addPair u v L (pairColumn (h+1) F A) =
      pairEntry F A u * pairEntry F A v * L (pairColumn h F A) := by
  have e : (fun w : Words σ h => pairColumn (h+1) F A (Fin.cons u (Fin.cons v w))) =
      (pairEntry F A u * pairEntry F A v) • pairColumn h F A := by
    funext w
    change (∏ j : Fin (2*h+1+1), pairEntry F A ((Fin.cons u (Fin.cons v w) : Fin (2*h+1+1) → Letter σ) j)) = _
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, pairColumn, mul_assoc]
  change L _ = _
  rw [e,map_smul,smul_eq_mul]

/-- For s = none this minor multiplies by the fixed determinant. For a
moving pair it gives a numerator of the comparison matrix. -/
def pairMinor {h : ℕ} (s : Option σ) (i j : Fin 2) (L : Form σ h) : Form σ (h+1) :=
  if i = 0 then
    addPair (none,1,1) (s,0,j) L - addPair (none,0,1) (s,1,j) L
  else
    addPair (none,0,0) (s,1,j) L - addPair (none,1,0) (s,0,j) L

theorem pairMinor_apply {h : ℕ} (s : Option σ) (i j : Fin 2) (L : Form σ h)
    (F : Frame ℂ) (A : σ → Frame ℂ) :
    pairMinor s i j L (pairColumn (h+1) F A) =
      (F.adjugate * s.elim F A) i j * L (pairColumn h F A) := by
  fin_cases i <;>
    simp [pairMinor, addPair_apply, pairEntry, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem many_readout (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) :
    ∃ n : ℕ, ∀ h ≥ n, ∃ L : Form σ h, ∀ (F : Frame ℂ) (A : σ → Frame ℂ),
      F.det ≠ 0 → L (pairColumn h F A) =
        F.det ^ h * aeval (manyEntries Empty.elim (fun i => F⁻¹ * A i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,?_⟩
    rintro h -
    induction h with
    | zero =>
      refine ⟨(algebraMap ℚ ℂ c) • LinearMap.proj (fun i => Fin.elim0 i), ?_⟩
      intros
      simp [pairColumn]
    | succ h ih =>
      obtain ⟨L,hL⟩ := ih
      refine ⟨pairMinor none 0 0 L,fun F A hf => ?_⟩
      rw [pairMinor_apply, hL F A hf]
      change (F.adjugate * F) 0 0 * _ = _
      rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, pow_succ]
      ring
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    refine ⟨max m n,fun h hh => ?_⟩
    obtain ⟨L,hL⟩ := hm h (le_trans (le_max_left _ _) hh)
    obtain ⟨M,hM⟩ := hn h (le_trans (le_max_right _ _) hh)
    refine ⟨L+M,fun F A hf => ?_⟩
    rw [LinearMap.add_apply,hL F A hf,hM F A hf,map_add,mul_add]
  | mul_X p x hp =>
    obtain ⟨n,hn⟩ := hp
    rcases x with x | ⟨s,i,j⟩
    · exact x.elim
    refine ⟨n+1,fun h hh => ?_⟩
    cases h with
    | zero => omega
    | succ h =>
      obtain ⟨L,hL⟩ := hn h (Nat.le_of_succ_le_succ hh)
      refine ⟨pairMinor (some s) i j L,fun F A hf => ?_⟩
      have he : F.adjugate = F.det • F⁻¹ := by
        calc
          _ = F.adjugate * (F * F⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hf),mul_one]
          _ = _ := by rw [← mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,one_mul]
      rw [pairMinor_apply,hL F A hf,he,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,
        pow_succ,map_mul,aeval_X]
      simp only [manyEntries,Sum.elim_inr,Option.elim_some]
      ring

end
end Q484.CrystalFull


