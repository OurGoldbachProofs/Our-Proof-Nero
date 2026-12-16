import Mathlib

namespace Q484.Geometry
noncomputable section
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

private def graphDual (φ : R →ₐ[K] K) :
    letI := φ.toRingHom.toAlgebra
    Derivation K R K → (R →ₐ[K] DualNumber K) := by
  letI := φ.toRingHom.toAlgebra
  intro d
  exact
    { toFun := fun r => ⟨φ r, d r⟩
      map_zero' := TrivSqZeroExt.ext (map_zero φ) (map_zero d)
      map_one' := TrivSqZeroExt.ext (map_one φ) d.map_one_eq_zero
      map_add' := fun a b => TrivSqZeroExt.ext (map_add φ a b) (map_add d a b)
      map_mul' := fun a b => TrivSqZeroExt.ext (map_mul φ a b) (by
        change d (a*b) = φ a * d b + d a * φ b
        rw [mul_comm (d a)]
        exact d.leibniz a b)
      commutes' := fun k => TrivSqZeroExt.ext (φ.commutes k) (d.map_algebraMap k) }

private def readDual (φ : R →ₐ[K] K) (u : R →ₐ[K] DualNumber K)
    (hu : ∀ r, (u r).fst = φ r) :
    letI := φ.toRingHom.toAlgebra
    Derivation K R K := by
  letI := φ.toRingHom.toAlgebra
  exact
    { toLinearMap :=
        { toFun := fun r => (u r).snd
          map_add' := fun a b => by rw [map_add]; rfl
          map_smul' := fun k a => by rw [map_smul]; rfl }
      map_one_eq_zero' := by change (u 1).snd = 0; rw [map_one]; rfl
      leibniz' := fun a b => by
        change (u (a*b)).snd = φ a * (u b).snd + φ b * (u a).snd
        rw [map_mul]
        change (u a).fst * (u b).snd + (u a).snd * (u b).fst = _
        rw [hu, hu, mul_comm (u a).snd] }

theorem etaleDual (f : R →ₐ[K] S) (φ : S →ₐ[K] K)
    (h : ∀ u : R →ₐ[K] DualNumber K, (∀ r, (u r).fst = φ (f r)) →
      ∃! v : S →ₐ[K] DualNumber K, (∀ s, (v s).fst = φ s) ∧ ∀ r, v (f r) = u r) :
    letI := φ.toRingHom.toAlgebra
    letI := (φ.comp f).toRingHom.toAlgebra
    ∀ d : Derivation K R K, ∃! D : Derivation K S K, ∀ r, D (f r) = d r := by
  letI := φ.toRingHom.toAlgebra
  letI := (φ.comp f).toRingHom.toAlgebra
  intro d
  obtain ⟨v, ⟨hv, he⟩, hu⟩ := h (graphDual (φ.comp f) d) (fun _ => rfl)
  refine ⟨readDual φ v hv, fun r => congrArg TrivSqZeroExt.snd (he r), ?_⟩
  intro D hD
  have eq := hu (graphDual φ D) ⟨fun _ => rfl, fun r => TrivSqZeroExt.ext rfl (hD r)⟩
  ext s
  exact congrArg (fun g : S →ₐ[K] DualNumber K => (g s).snd) eq

theorem etaleDual_bijective (f : R →ₐ[K] S) (φ : S →ₐ[K] K)
    (h : ∀ u : R →ₐ[K] DualNumber K, (∀ r, (u r).fst = φ (f r)) →
      ∃! v : S →ₐ[K] DualNumber K, (∀ s, (v s).fst = φ s) ∧ ∀ r, v (f r) = u r) :
    letI := φ.toRingHom.toAlgebra
    letI := (φ.comp f).toRingHom.toAlgebra
    ∀ d : Derivation K S K → Derivation K R K,
      (∀ D r, d D r = D (f r)) → Function.Bijective d := by
  letI := φ.toRingHom.toAlgebra
  letI := (φ.comp f).toRingHom.toAlgebra
  intro d hd
  constructor
  · intro D E he
    exact (etaleDual f φ h (d E)).unique
      (fun r => (hd D r).symm.trans (congrArg (fun u : Derivation K R K => u r) he))
      (fun r => (hd E r).symm)
  · intro u
    obtain ⟨D, hD, _⟩ := etaleDual f φ h u
    refine ⟨D, ?_⟩
    ext r
    exact (hd D r).trans (hD r)

end
end Q484.Geometry
