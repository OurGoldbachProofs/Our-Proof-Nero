import Mathlib
open Filter Finset
namespace Gaps.Density

private theorem grid {a b u : ℝ} {m y r : ℕ} (ha : 0 < a)
    (hm : 0 < (m : ℝ)) (hw : u * (2 * m) ≤ b-a)
    (hy : 1 ≤ u * y) (hr : r ≤ ⌊u*y⌋₊) :
    a*y ≤ ((m * (⌊a*y/m⌋₊+1+r) : ℕ) : ℝ) ∧
    ((m * (⌊a*y/m⌋₊+1+r) : ℕ) : ℝ) ≤ b*y := by
  push_cast
  have lo := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one (a*y/m))
  have hi := (le_div_iff₀ hm).mp (Nat.floor_le (show 0 ≤ a*y/m by positivity))
  have h : (r : ℝ) ≤ u*y := (Nat.cast_le.mpr hr).trans (Nat.floor_le (by linarith))
  constructor
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hm.le]
  · nlinarith [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) y),
      mul_le_mul_of_nonneg_right h hm.le, mul_le_mul_of_nonneg_right hy hm.le]

theorem shifts {K : ℕ} (hK : 0 < K) (a b : Fin K → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, b i < 1) (hl : ∀ i, a i < b i)
    (hsep : ∀ i j, i < j → b i < a j) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℕ in atTop, ∃ S : Finset (Finset ℕ),
      c * (y:ℝ)^K ≤ S.card ∧ ∀ H ∈ S, H ∈ (range (y+1)).powersetCard K ∧
        ∃ h : Fin K → ℕ, StrictMono h ∧ H = univ.image h ∧
          ∀ i, K.factorial ∣ h i ∧ a i * y ≤ (h i:ℝ) ∧ (h i:ℝ) ≤ b i * y := by
  obtain ⟨j, _, hj⟩ := exists_min_image (univ : Finset (Fin K)) (fun i => b i-a i)
    ⟨⟨0,hK⟩,mem_univ _⟩
  have hm : 0 < (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
  let u := (b j-a j) / (2*K.factorial)
  have hu : 0 < u := div_pos (sub_pos.mpr (hl j)) (by positivity)
  have hw (i) : u * (2*K.factorial) ≤ b i-a i :=
    (div_mul_cancel₀ _ (by positivity : (2*(K.factorial:ℝ)) ≠ 0)).le.trans (hj i (mem_univ _))
  obtain ⟨n, hn⟩ := exists_nat_gt (1/u)
  refine ⟨u^K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 1] with y yn yp
  have hy : 1 ≤ u*y := by
    rw [mul_comm]
    exact (div_le_iff₀ hu).mp (hn.le.trans (Nat.cast_le.mpr yn))
  have py : 0 < (y:ℝ) := by exact_mod_cast yp
  let f (v : Fin K → Fin (⌊u*y⌋₊+1)) (i : Fin K) :=
    K.factorial * (⌊a i*y/K.factorial⌋₊+1+(v i).val)
  have bounds (v i) : a i*y ≤ (f v i:ℝ) ∧ (f v i:ℝ) ≤ b i*y :=
    grid (ha i) hm (hw i) hy (Nat.le_of_lt_succ (v i).isLt)
  have order (v w i j) (lt : i < j) : f v i < f w j := by
    have h := (bounds v i).2.trans_lt ((mul_lt_mul_of_pos_right (hsep i j lt) py).trans_le
      (bounds w j).1)
    exact_mod_cast h
  have mono (v) : StrictMono (f v) := fun _ _ => order v v _ _
  have inj : Function.Injective (fun v => univ.image (f v)) := by
    intro v w eq
    funext i
    have h : f v i ∈ univ.image (f w) := by
      change univ.image (f v) = univ.image (f w) at eq
      rw [← eq]
      exact mem_image_of_mem _ (mem_univ i)
    obtain ⟨j,_,e⟩ := mem_image.mp h
    have ij : i = j := le_antisymm (le_of_not_gt fun h => (order w v j i h).ne e)
      (le_of_not_gt fun h => (order v w i j h).ne e.symm)
    subst j
    exact Fin.ext (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos K) e.symm))
  refine ⟨univ.image (fun v => univ.image (f v)),?_,?_⟩
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin, ← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one _).le _
  · intro H hH
    obtain ⟨v,_,rfl⟩ := mem_image.mp hH
    refine ⟨mem_powersetCard.mpr ⟨?_,by rw [card_image_of_injective _ (mono v).injective,
      card_univ,Fintype.card_fin]⟩,f v,mono v,rfl,fun i => ⟨dvd_mul_right _ _,bounds v i⟩⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have e := (bounds v i).2.trans_lt (mul_lt_mul_of_pos_right (hb i) py)
    rw [one_mul] at e
    exact mem_range.mpr (Nat.lt_succ_of_lt (by exact_mod_cast e))
#print axioms shifts
end Gaps.Density
