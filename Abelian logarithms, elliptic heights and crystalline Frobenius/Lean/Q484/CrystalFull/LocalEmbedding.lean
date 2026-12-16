import Q484.CrystalFull.LocalAlgebraic
import Q484.Crystal.TraceResidueClosed

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

theorem residue_embedding_adjust {K k : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] [Field k]
    (B : ValuationSubring K) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k]
    [Algebra (ZMod p) (ResidueField B)]
    (u v : k →+* ResidueField B) :
    ∃ ρ : ResidueField B ≃+* ResidueField B, ρ.toRingHom.comp u = v := by
  letI := trace_residue_closed B
  letI := residue_algebraic_over_field B (ZMod p)
  letI : Algebra k (ResidueField B) := u.toAlgebra
  have comm (f : k →+* ResidueField B) :
      f.comp (algebraMap (ZMod p) k) = algebraMap (ZMod p) (ResidueField B) := by
    apply RingHom.ext
    intro x
    rw [← ZMod.natCast_zmod_val x]
    simp
  letI : IsScalarTower (ZMod p) k (ResidueField B) :=
    IsScalarTower.of_algebraMap_eq fun x => (DFunLike.congr_fun (comm u) x).symm
  let a : k →ₐ[ZMod p] ResidueField B :=
    { v with commutes' := fun x => DFunLike.congr_fun (comm v) x }
  let e := AlgEquiv.ofBijective (a.liftNormal (ResidueField B))
    (AlgHom.normal_bijective (ZMod p) (ResidueField B) (ResidueField B) _)
  exact ⟨e.toRingEquiv,RingHom.ext fun x => a.liftNormal_commutes (ResidueField B) x⟩

end Q484.CrystalFull
