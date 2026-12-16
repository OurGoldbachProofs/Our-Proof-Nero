import Q473Plus.ResiduePair

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge Matrix Exact.Words

variable {p n : ℕ} [Fact p.Prime] {I X : Type*} [AddCommGroup X]
    [Fintype I] [DecidableEq I]

theorem residue_change
    (g : (I → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))) :
    ∃ e : ((Fin n → ZMod p) × (Fin n → ZMod p)) ≃ₗ[ZMod p] (I → ZMod p),
      ∀ v, e (residueReduction p n (g v)) = fun i => PadicInt.toZMod (v i) := by
  let r : (I → ℤ_[p]) →+ (I → ZMod p) :=
    { toFun := fun v i => PadicInt.toZMod (v i)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  let s := (residueReduction p n).comp g.toAddMonoidHom
  have onto : Function.Surjective s := (residueReduction_surjective p n).comp g.surjective
  have hr (v) : r v = 0 ↔ ∃ w, v = p • w := by
    constructor
    · intro h
      have d (i : I) : (p : ℤ_[p]) ∣ v i := by
        rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod,
          RingHom.mem_ker]
        exact congrFun h i
      choose w hw using d
      exact ⟨w,funext fun i => by rw [hw,Pi.smul_apply,nsmul_eq_mul]⟩
    · rintro ⟨w,rfl⟩
      rw [map_nsmul]
      ext i
      simp [nsmul_eq_mul]
  have hs (v) : s v = 0 ↔ r v = 0 := by
    rw [hr]
    constructor
    · intro h
      have d (a : Fin n → ℤ_[p]) (ha : ∀ i, PadicInt.toZMod (a i) = 0) :
          ∃ b : Fin n → ℤ_[p], a = p • b := by
        have hd (i : Fin n) : (p : ℤ_[p]) ∣ a i := by
          rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod,
            RingHom.mem_ker]
          exact ha i
        choose b hb using hd
        exact ⟨b,funext fun i => by rw [hb,Pi.smul_apply,nsmul_eq_mul]⟩
      obtain ⟨a,ha⟩ := d (g v).1 (congrFun (congrArg Prod.fst h))
      obtain ⟨b,hb⟩ := d (g v).2 (congrFun (congrArg Prod.snd h))
      exact ⟨g.symm (a,b),g.injective (by rw [map_nsmul,g.apply_symm_apply]; exact Prod.ext ha hb)⟩
    · rintro ⟨w,rfl⟩
      rw [map_nsmul]
      apply Prod.ext <;> funext i <;> simp [nsmul_eq_mul]
  let t := AddMonoidHom.liftOfSurjective s onto ⟨r,fun x hx => (hs x).mp hx⟩
  have ht (x) : t (s x) = r x := by simp [t]
  have inj : Function.Injective t := by
    intro x y e
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    rw [ht,ht] at e
    rw [← sub_eq_zero,← map_sub,hs,map_sub,e,sub_self]
  have sur : Function.Surjective t := by
    intro x
    refine ⟨s (fun i => ((x i).val : ℤ_[p])),?_⟩
    rw [ht]
    ext i
    simp [r]
  let l : ((Fin n → ZMod p) × (Fin n → ZMod p)) →ₗ[ZMod p] (I → ZMod p) :=
    { toAddHom := t.toAddHom
      map_smul' := by
        intro c x
        change t (c • x) = c • t x
        conv_lhs => rw [← ZMod.natCast_zmod_val c,Nat.cast_smul_eq_nsmul,map_nsmul]
        rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val] }
  exact ⟨LinearEquiv.ofBijective l ⟨inj,sur⟩,ht⟩

theorem plane_pairing (E : LayerCoordinates p I X)
    (g : (I → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))) :
    ∃ e : killedBy X p 1 ≃+ Module.Dual (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p)),
    ∀ v x, levelPair E 1 (by decide) v x = 0 ↔ e x (residueReduction p n (g v)) = 0 := by
  obtain ⟨l,hl⟩ := residue_change g
  refine ⟨((residueCoords E).trans (dotProductEquiv (ZMod p) I).toAddEquiv).trans
    l.dualMap.toAddEquiv,?_⟩
  intro v x
  change levelPair E 1 _ v x = 0 ↔ dotProduct (residueCoords E x) (l (residueReduction p n (g v))) = 0
  rw [hl]
  exact residue_pair E v x

end Q473Plus
