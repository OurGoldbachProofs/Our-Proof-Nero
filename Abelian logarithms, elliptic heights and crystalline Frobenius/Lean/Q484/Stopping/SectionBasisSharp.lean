import Q484.Stopping.SectionBasis

namespace Q484.Stopping
open Q484.Main Finset
variable {κ : Type} [Fintype κ]

private theorem rowMinor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (H : Fin n → ℕ) (h : ∀ i j, (A i j).natAbs ≤ H i) :
    A.det.natAbs ≤ n.factorial * ∏ i, H i := by
  rw [Matrix.det_apply]
  have triangle {α : Type} (s : Finset α) (u : α → ℤ) :
      (∑ i ∈ s, u i).natAbs ≤ ∑ i ∈ s, (u i).natAbs := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  refine (triangle _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ i, H i := by
      apply sum_le_sum
      intro σ _
      change (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, A (σ i) i).natAbs ≤ ∏ i, H i
      rw [Int.natAbs_mul]
      have hs : ((Equiv.Perm.sign σ : ℤˣ) : ℤ).natAbs = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
      rw [hs, one_mul, ← Equiv.prod_comp σ H]
      suffices ∀ s : Finset (Fin n),
          (∏ i ∈ s, A (σ i) i).natAbs ≤ ∏ i ∈ s, H (σ i) from this univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [prod_insert ha, prod_insert ha, Int.natAbs_mul]
        exact Nat.mul_le_mul (h _ _) ih
    _ = _ := by simp [Fintype.card_perm]

private theorem rowNumerator {n : ℕ} {J : Type*}
    (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin n) J ℤ) (H : Fin n → ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ H i) (hB : ∀ i j, (B i j).natAbs ≤ H i)
    (i : Fin n) (j : J) :
    ((A.adjugate * B) i j).natAbs ≤ n.factorial * ∏ k, H k := by
  change (A.adjugate.mulVec (fun k => B k j) i).natAbs ≤ _
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  apply rowMinor
  intro a b
  by_cases h : b = i
  · subst b
    simpa using hB a j
  · simpa [Matrix.updateCol_ne h] using hA a b

private theorem rowPivot {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {L : Submodule ℤ (Fin n ⊕ J → ℤ)}
    {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin n) J ℤ} {R : Fin n → ℕ}
    (hL : ∀ x, x ∈ L ↔ A.mulVec (x ∘ Sum.inl) + B.mulVec (x ∘ Sum.inr) = 0)
    (hne : A.det ≠ 0)
    (hA : ∀ i j, (A i j).natAbs ≤ R i) (hB : ∀ i j, (B i j).natAbs ≤ R i) :
    ∃ b : Module.Basis J ℤ L, ∀ j k,
      |(b j : Fin n ⊕ J → ℤ) k| ≤ (n.factorial : ℤ) * ((∏ i, R i : ℕ) : ℤ) * Fintype.card J := by
  have bound : |A.det| ≤ ((n.factorial * (∏ i, R i) : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast rowMinor A R hA
  have num (i : Fin n) (j : J) :
      |(A.adjugate * B) i j| ≤ ((n.factorial * (∏ i, R i) : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast rowNumerator A B R hA hB i j
  have eq : A * (A.adjugate * B) = A.det • B := by
    rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  suffices ∃ b : Module.Basis J ℤ L, ∀ j k,
      |(b j : Fin n ⊕ J → ℤ) k| ≤ (Fintype.card J : ℤ) * ((n.factorial * (∏ i, R i) : ℕ) : ℤ) by
    obtain ⟨b, hb⟩ := this
    refine ⟨b, fun j k => ?_⟩
    rw [mul_comm _ (Fintype.card J : ℤ)]
    simpa using hb j k
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_of_neg h] at bound
    refine pivotBasis hL hne (neg_pos.mpr h) (C := A.adjugate * B) ?_ bound num
    rw [neg_smul, neg_neg, eq]
  · rw [abs_of_pos h] at bound
    refine pivotBasis hL hne h (C := -(A.adjugate * B)) ?_ bound ?_
    · rw [Matrix.mul_neg, eq]
    · intro i j
      simpa using num i j


private theorem sectionAux
    (F : Set (κ → ℤ)) (L : Submodule ℤ (κ → ℤ)) (R : (κ → ℤ) → ℕ) (H : ℕ → ℕ)
    (hL : ∀ x, x ∈ L ↔ ∀ f ∈ F, ∑ k, f k * x k = 0)
    (hR : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R f)
    (hprod : ∀ n (f : Fin n → κ → ℤ), (∀ i, f i ∈ F) → Function.Injective f →
      (∏ i, R (f i)) ≤ H n) :
    ∃ n m : ℕ, n + m = Fintype.card κ ∧ ∃ b : Module.Basis (Fin m) ℤ L,
      ∀ j k, |(b j : κ → ℤ) k| ≤ (n.factorial : ℤ) * (H n : ℤ) * m := by
  classical
  obtain ⟨n,f,hf,hi,hs⟩ := rowBasis F
  obtain ⟨p,hp⟩ := integralForm_column_basis f hi
  let J := {k : κ // k ∉ Set.range p}
  let e : Fin n ⊕ J ≃ κ :=
    (Equiv.sumCongr (Equiv.ofInjective p p.injective) (Equiv.refl J)).trans
      (Equiv.sumCompl (fun k => k ∈ Set.range p))
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => f i (p j)
  let B : Matrix (Fin n) J ℤ := Matrix.of fun i j => f i (e (.inr j))
  have hA : A.det ≠ 0 := by
    intro hz
    apply hp
    change ((Int.castRingHom ℂ).mapMatrix A).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  let T : (Fin n ⊕ J → ℤ) →ₗ[ℤ] (κ → ℤ) :=
    { toFun := fun x k => x (e.symm k)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let M := L.comap T
  have mem (x : Fin n ⊕ J → ℤ) : x ∈ M ↔
      A.mulVec (x ∘ Sum.inl) + B.mulVec (x ∘ Sum.inr) = 0 := by
    have hx : T x ∈ L ↔ (fun k => (T x k : ℂ)) ∈ equationSpace ℂ F := by
      simp only [hL, equationSpace_iff, integralForm_int_cast, Int.cast_eq_zero]
    change T x ∈ L ↔ _
    rw [hx, rowBasis_equationSpace hs, funext_iff]
    apply forall_congr'
    intro i
    rw [integralForm_int_cast, Int.cast_eq_zero, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [show ∀ a, T x (e a) = x a from fun a => congrArg x (e.symm_apply_apply a)]
    rfl
  obtain ⟨b,hb⟩ := rowPivot mem hA (R := fun i => R (f i))
    (fun i j => hR _ (hf i) (p j)) (fun i j => hR _ (hf i) (e (.inr j)))
  let U : M ≃ₗ[ℤ] L :=
    { toFun := fun x => ⟨T x, x.property⟩
      invFun := fun y => ⟨(y : κ → ℤ) ∘ e, by
        change T ((y : κ → ℤ) ∘ e) ∈ L
        have he : T ((y : κ → ℤ) ∘ e) = y.val :=
          funext fun k => congrArg y.val (e.apply_symm_apply k)
        rw [he]
        exact y.property⟩
      left_inv := fun x => Subtype.ext (funext fun a => congrArg x.val (e.symm_apply_apply a))
      right_inv := fun y => Subtype.ext (funext fun k => congrArg y.val (e.apply_symm_apply k))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨n, Fintype.card J, ?_, (b.map U).reindex (Fintype.equivFin J), ?_⟩
  · simpa using Fintype.card_congr e
  · intro j k
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    have hinj : Function.Injective f := fun _ _ h => hi.injective (by rw [h])
    exact (hb _ (e.symm k)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hprod n f hf hinj) (by positivity))
      (by positivity))


/-- The additional equation contributes at most one large factor. -/
theorem sectionBasisSharp (F : Set (κ → ℤ)) (g : κ → ℤ) (R T : ℕ)
    (hF : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R) (hg : ∀ i, (g i).natAbs ≤ T)
    (hpos : 0 < max R T) :
    ∃ r m : ℕ, r + m = Fintype.card κ ∧
      ∃ b : Module.Basis (Fin m) ℤ (integralSolutions (insert g F)),
      (∀ i k, |(b i : κ → ℤ) k| ≤ (r.factorial : ℤ) * (R : ℤ)^(r-1) *
        ((max R T : ℕ) : ℤ) * m) ∧
      equationSpace ℚ (insert g F) = Submodule.span ℚ
        (Set.range fun i => fun k => ((b i : κ → ℤ) k : ℚ)) := by
  classical
  let W := fun f : κ → ℤ => if f = g then max R T else R
  have h (f) (hf : f ∈ insert g F) (k) : (f k).natAbs ≤ W f := by
    by_cases e : f = g
    · subst f
      simpa [W] using (hg k).trans (le_max_right R T)
    · simpa [W,e] using hF f ((Set.mem_insert_iff.mp hf).resolve_left e) k
  have prodBound (n : ℕ) (f : Fin n → κ → ℤ) (_ : ∀ i, f i ∈ insert g F)
      (hinj : Function.Injective f) : (∏ i, W (f i)) ≤ R^(n-1) * max R T := by
    by_cases hn : n = 0
    · subst n
      simpa using (show 1 ≤ max R T from hpos)
    obtain ⟨j,hj⟩ : ∃ j : Fin n, ∀ i, i ≠ j → f i ≠ g := by
      by_cases he : ∃ i, f i = g
      · obtain ⟨j,hj⟩ := he
        exact ⟨j,fun i hij hgi => hij (hinj (hgi.trans hj.symm))⟩
      · exact ⟨⟨0,Nat.pos_of_ne_zero hn⟩,fun i _ hgi => he ⟨i,hgi⟩⟩
    rw [← Finset.prod_erase_mul _ _ (mem_univ j)]
    apply Nat.mul_le_mul
    · have eq : ∏ i ∈ univ.erase j, W (f i) = ∏ _i ∈ univ.erase j, R :=
        prod_congr rfl fun i hi => by simp [W,hj i (mem_erase.mp hi).1]
      rw [eq, prod_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
    · unfold W
      split
      · exact le_rfl
      · exact le_max_left _ _
  obtain ⟨r,m,he,b,hb⟩ := sectionAux _ _ W (fun n => R^(n-1) * max R T)
    (integralSolutions_iff _) h prodBound
  refine ⟨r,m,he,b,?_,saturatedSpan _ _ (integralSolutions_iff _) b⟩
  intro i k
  simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hb i k

end Q484.Stopping

