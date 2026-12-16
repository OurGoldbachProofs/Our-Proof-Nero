import Q484.CrystalFull.ManyRestriction
namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.General
attribute [local instance] primeFact weierstrassAction
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

theorem reducedPair_matrix (p : Nat.Primes) (i : Option σ) (g : L ≃ₐ[K] L) :
    (reducedPair d p i g).val = (d i).finiteMatrix p.val p.property.ne_zero g := by
  let h : p.val ∣ p.val^1 := by simp
  rw [← (d i).finiteReduce p.property.ne_zero (pow_ne_zero 1 p.property.ne_zero) h g,
    ← (d i).tateSpec g p 1]
  apply Matrix.ext
  intro k j
  exact (tateOne ((d i).tateMatrix g p k j)).symm

theorem reducedPair_fixed (p : Nat.Primes) (i : Option σ) (g : L ≃ₐ[K] L)
    {N : ℕ} (hn : N ≠ 0) (hp : p.val ∣ N)
    (fixed : ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
      g • x.val = x.val) : reducedPair d p i g = 1 := by
  have he : (d i).finiteMatrix N hn g = (d i).finiteMatrix N hn 1 := by
    apply Matrix.ext
    intro k j
    let x := ((d i).basis N hn).symm ((1 : Mat2 (ZMod N)) 0 j,(1 : Mat2 (ZMod N)) 1 j)
    have hh : torsionTranslate N g x = torsionTranslate N (1 : L ≃ₐ[K] L) x := by
      apply Subtype.ext
      change g • x.val = (1 : L ≃ₐ[K] L) • x.val
      rw [fixed,one_smul]
    change (if k = 0 then ((d i).basis N hn (torsionTranslate N g x)).1 else
      ((d i).basis N hn (torsionTranslate N g x)).2) = _
    rw [hh]
    rfl
  rw [← map_one (reducedPair d p i)]
  apply Units.ext
  rw [reducedPair_matrix, reducedPair_matrix, ← (d i).finiteReduce p.property.ne_zero hn hp g,
    he, (d i).finiteReduce p.property.ne_zero hn hp 1]


theorem torsion_descent [Normal K L] (M : Type) [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M] (h : ℕ)
    (pool : Finset ℕ) [inst : ∀ p : ↥pool, Fact p.val.Prime]
    {N : ℕ} (hn : N ≠ 0) (hd : ∀ p : ↥pool, p.val ∣ N)
    (fixed : ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
      ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
        g • x.val = x.val) :
    ∃ ρ : ∀ p : ↥pool, (M ≃ₐ[K] M) →* PoolEquiv σ h p.val,
      ∃ res : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M), Function.Surjective res ∧
        ∀ g p, ρ p (res g) = poolGalois d h pool g p := by
  apply restriction_descent d h pool M
  intro g hg p i
  exact reducedPair_fixed d ⟨p.val,(inst p).out⟩ i g hn (hd p) (fixed g hg i)

end
end Q484.CrystalFull
