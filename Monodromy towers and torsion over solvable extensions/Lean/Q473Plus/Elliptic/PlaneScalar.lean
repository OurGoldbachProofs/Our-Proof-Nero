import Q473Plus.Elliptic.QuotientScalar

namespace Q473Plus.Elliptic
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge Exact.Words
variable {K : Type} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

theorem integer_iso (analytic : GeometricUniformisation) (A : AbelianVariety K)
    (hd : 0 < A.dim) (ends : ∀ r : ↥(geometricEndRing A), ∃ z : ℤ, r = z) :
    Nonempty (↥(geometricEndRing A) ≃+* ℤ) := by
  let i := Int.castRingHom ↥(geometricEndRing A)
  have inj : Function.Injective i := by
    intro x y h
    by_contra hne
    let m := (x-y).natAbs + 1
    have hm : (m : ℤ) ∣ x-y := by
      apply scalar_divisor analytic A hd m (Nat.succ_pos _) (x-y)
      intro t _
      have eq := congrArg (fun r : ↥(geometricEndRing A) => r.val t) h
      change (x : ↥(geometricEndRing A)).val t = (y : ↥(geometricEndRing A)).val t at eq
      rw [integer_action,integer_action] at eq
      rw [sub_smul,eq,sub_self]
    obtain ⟨k,hk⟩ := hm
    have dvd : m ∣ (x-y).natAbs := by
      refine ⟨k.natAbs,?_⟩
      rw [hk,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.not_succ_le_self _) (Nat.le_of_dvd
      (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) dvd)
  have sur : Function.Surjective i := by
    intro r
    obtain ⟨z,hz⟩ := ends r
    exact ⟨z,hz.symm⟩
  exact ⟨(RingEquiv.ofBijective i ⟨inj,sur⟩).symm⟩

theorem plane_scalar_isogeny (analytic : Q473.ModelBridge.GeometricUniformisation)
    (quotients : HasFiniteQuotients) (A : AbelianVariety K) (dim : A.dim = n)
    (ends : ∀ r : ↥(geometricEndRing A), ∃ z : ℤ, r = z)
    (first last middle : Fin n) (hm : middle ≠ last)
    (E : LayerCoordinates p (Fin (2*n)) A.Points)
    (g : (Fin (2*n) → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (triv : ∀ σ : Gal K, ∀ x : killedBy A.Points p 1, σ • x.val = x.val)
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0) :
    ∃ (B : AbelianVariety K) (f : GroundMap A B) (u : GroundMap B A)
      (F : LayerCoordinates p (Fin (2*n)) B.Points),
      B.dim = n ∧ Nonempty (↥(geometricEndRing B) ≃+* ℤ) ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∀ x, u.pts (f.pts x) = p • x) ∧
      (∀ y, f.pts (u.pts y) = p • y) ∧
      (∀ l : ℕ, l.Prime → l ≠ p → ∀ y : SolTorsion B, l • y = 0 → y = 0) ∧
      (g.toAddMonoidHom.comp (tatePull E F f.pts)).range =
        (planeMap first last middle).range.comap (residueReduction p n) := by
  obtain ⟨B,f,u,F,d,fin,card,sur,uf,fu,other,ann⟩ :=
    plane_lattice_isogeny analytic quotients A dim first last middle hm E g triv away
  have hd : 0 < B.dim := by rw [d]; exact Nat.zero_lt_of_lt first.isLt
  have he := quotient_integer_ends analytic hd f u p (Fact.out : p.Prime).pos sur fu ends
  exact ⟨B,f,u,F,d,integer_iso analytic B hd he,fin,card,sur,uf,fu,other,ann⟩

end Q473Plus.Elliptic
