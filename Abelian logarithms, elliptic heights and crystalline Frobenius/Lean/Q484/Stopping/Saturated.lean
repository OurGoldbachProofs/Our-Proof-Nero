import Q484.Stopping.RowBasis
import Q484.Stopping.ColumnBasis
import Q484.Stopping.PivotBasisBound

namespace Q484.Stopping

/-- L1214. A bounded integral basis for the entire solution lattice.
The independent rows and a nonsingular minor are both selected internally. -/
theorem saturatedBasis {κ : Type*} [Fintype κ]
    (F : Set (κ → ℤ)) (L : Submodule ℤ (κ → ℤ)) (R : ℕ)
    (hL : ∀ x, x ∈ L ↔ ∀ f ∈ F, ∑ k, f k * x k = 0)
    (hR : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ R) :
    ∃ n m : ℕ, n + m = Fintype.card κ ∧ ∃ b : Module.Basis (Fin m) ℤ L,
      ∀ j k, |(b j : κ → ℤ) k| ≤ (n.factorial : ℤ) * (R : ℤ)^n * m := by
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
  obtain ⟨b,hb⟩ := pivotBasisBound mem hA (R := R)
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
    exact hb _ (e.symm k)

/-- Clearing a single common denominator turns a rational solution into an
integral one. Any basis of the full integral kernel thus spans over ℚ. -/
theorem saturatedSpan {κ ι : Type*} [Fintype κ] [Fintype ι]
    (F : Set (κ → ℤ)) (L : Submodule ℤ (κ → ℤ))
    (hL : ∀ x, x ∈ L ↔ ∀ f ∈ F, ∑ k, f k * x k = 0) (b : Module.Basis ι ℤ L) :
    equationSpace ℚ F = Submodule.span ℚ
      (Set.range fun j => fun i => ((b j : κ → ℤ) i : ℚ)) := by
  classical
  have mem (x : κ → ℤ) : x ∈ L ↔ (fun k => (x k : ℚ)) ∈ equationSpace ℚ F := by
    simp only [hL, equationSpace_iff, integralForm_int_cast, Int.cast_eq_zero]
  apply le_antisymm
  · intro x hx
    let m : ℤ := ∏ i, ((x i).den : ℤ)
    have hm : 0 < m := Finset.prod_pos fun i _ => by exact_mod_cast (x i).den_pos
    have div (j : κ) : ((x j).den : ℤ) ∣ m :=
      Finset.dvd_prod_of_mem (fun i => ((x i).den : ℤ)) (Finset.mem_univ j)
    choose t ht using div
    let z : κ → ℤ := fun i => (x i).num * t i
    have hz : (m : ℚ) • x = (fun i => (z i : ℚ)) := by
      funext i
      simp only [z, Pi.smul_apply, smul_eq_mul, ht i, Int.cast_mul, Int.cast_natCast]
      rw [show ((x i).den : ℚ) * t i * x i = x i * (x i).den * t i by ring,
        Rat.mul_den_eq_num]
    let y : L := ⟨z, (mem z).mpr (hz ▸ (equationSpace ℚ F).smul_mem (m : ℚ) hx)⟩
    have eq : (m : ℚ) • x = ∑ j, (b.repr y j : ℚ) •
        (fun i => ((b j : κ → ℤ) i : ℚ)) := by
      rw [hz]
      funext i
      have he := congrArg (fun u : L => (u : κ → ℤ) i) (b.sum_repr y)
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul] at he
      change ∑ j, b.repr y j * (b j : κ → ℤ) i = z i at he
      simp only [← he, Int.cast_sum, Int.cast_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hn : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [← inv_smul_smul₀ hn x, eq]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (mem _).mp (b j).property

end Q484.Stopping

