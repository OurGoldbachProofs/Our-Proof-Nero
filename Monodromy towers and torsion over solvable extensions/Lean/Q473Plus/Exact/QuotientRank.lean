import Q473Plus.Exact.QuotientBasis

noncomputable section
namespace Q473Plus.Exact
open Module Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge

variable {p : ℕ} [hp : Fact p.Prime] {N : Type*} [Fintype N] [DecidableEq N]

/-- A missing Smith direction produces a character assuming any specified
value. In particular its order is not bounded across finite levels. -/
theorem character_of_rank_ne (S : Submodule ℤ_[p] (N → ℤ_[p]))
    (hr : finrank ℤ_[p] S ≠ finrank ℤ_[p] (N → ℤ_[p]))
    {D : Type*} [AddCommGroup D] [Module ℤ_[p] D] (v : D) :
    ∃ (f : ((N → ℤ_[p]) ⧸ S) →ₗ[ℤ_[p]] D), ∃ x, f x = v := by
  classical
  obtain ⟨n,b,c,g,a,h⟩ := S.smithNormalForm (Pi.basisFun ℤ_[p] N)
  have hns : ¬ Function.Surjective g := by
    intro hg
    apply hr
    rw [finrank_eq_card_basis c, finrank_eq_card_basis b]
    exact Fintype.card_congr (Equiv.ofBijective g ⟨g.injective,hg⟩)
  unfold Function.Surjective at hns
  push Not at hns
  obtain ⟨j,hj⟩ := hns
  let l := b.constr ℤ_[p] (Pi.single j v)
  have hz : l.comp S.subtype = 0 := by
    apply c.ext
    intro i
    rw [LinearMap.comp_apply, Submodule.subtype_apply, h i, map_smul]
    simp [l, Pi.single_apply, hj i]
  have hk : S ≤ LinearMap.ker l := by
    intro x hx
    exact DFunLike.congr_fun hz (⟨x,hx⟩ : S)
  refine ⟨S.liftQ l hk,S.mkQ (b j),?_⟩
  change l (b j) = v
  simp [l]

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

theorem primaryFullRank (E : LayerCoordinates p N A.Points)
    (h : ℕ) [Finite (PrimaryTower A p h)] :
    finrank ℤ_[p] (integralCoinvariants (LayerCoordinates.representation (Gal K) E).range h) =
      finrank ℤ_[p] (N → ℤ_[p]) := by
  by_contra hr
  obtain ⟨n,hn,hb⟩ := primaryExponent A p h
  letI : Module ℤ_[p] (ZMod (p^(n+1))) := Module.compHom _ (PadicInt.toZModPow (n+1))
  obtain ⟨f,x,hx⟩ := character_of_rank_ne _ hr (1 : ZMod (p^(n+1)))
  let q := integralPointQuotientEquiv (Gal K) E (n+1) (Nat.succ_pos n) h
  let y := q.symm f
  have hy : y.val ∈ divisionLayers A p (n+1) h := by
    rw [divisionLayers_eq A hp.out]
    exact y.property
  let z : PrimaryTower A p h :=
    ⟨⟨⟨y.val.val,fun σ hσ => hy.1 σ
      (IntermediateField.fixingSubgroup_le (solvableLayer_le_solvableClosure K h) hσ),
      hy.2⟩, n+1, Subtype.ext y.val.property⟩, hy⟩
  have hkill : (p^n) • y = 0 := Subtype.ext (Subtype.ext (hb z))
  have hf : (p^n) • f = 0 := by
    have he := congrArg q hkill
    simpa only [map_nsmul, y, AddEquiv.apply_symm_apply, map_zero] using he
  have he : (p^n) • f x = 0 := DFunLike.congr_fun hf x
  rw [hx, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at he
  exact (not_le_of_gt (pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self n)))
    (Nat.le_of_dvd (pow_pos hp.out.pos n) he)

end Q473Plus.Exact
