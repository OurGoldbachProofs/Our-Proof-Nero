import Q484.MixedFull.SignedSample

namespace Q484.Mixed
open Q484.Arch Q484.Smooth Q484.FourierCut Q484.ChartPhysical
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {N d : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem divisionInverse (J : ℕ) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (M V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1) :
    let basis := signedColumns J (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ inv : Matrix (JetIndex d J × (Fin d → Fin N)) (JetIndex d J × G) ℂ,
      inv * basis = 1 ∧ basis * inv = 1 := by
  intro basis
  let ζ := ZMod.stdAddChar (1 : ZMod N)
  have hz : ζ ^ N = 1 := by
    rw [show ζ = Complex.exp (2 * Real.pi * Complex.I / N) from
      divisionRoot_exp (N := N) (RingHom.id ℂ) ζ rfl]
    exact (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one
  obtain ⟨χ,hinj,_,hval⟩ := divisionCharacter d (RingHom.id ℂ) ζ rfl hz
  obtain ⟨κ,_,hs⟩ := divisionFrequencies (α := Unit) (β := Unit)
    (RingHom.id ℂ) ζ rfl hz χ hval (RingHom.id ℂ) g
  let q := globalFrequencies κ (g⁻¹).val (divisionQ (α := Unit) (β := Unit) (d := d)) ((),())
  have hq : Function.Bijective q := (hs ((),())).1
  let e := Equiv.prodCongr (Equiv.refl (JetIndex d J)) (frequencyEquiv q hq).symm
  let U := simplexSampleU (RingHom.id ℂ) χ J M q
  let W := simplexSampleD (RingHom.id ℂ) χ J V q
  have hb : basis = U.submatrix id e :=
    signedSample J χ q hq (fun x => g.val.mulVec x.toAdd) (hs ((),())).2.2 M
  have pair : W * U = 1 ∧ U * W = 1 :=
    multiSample_inverse (simplexP (RingHom.id ℂ) χ) (simplexQ (RingHom.id ℂ) χ)
      (fun x (i : JetIndex d J) => simplexNode M (q x) i)
      (fun x => simplexInverse (J := J) (simplexInterpolant V (q x)))
      (simplexFourier (RingHom.id ℂ) χ hinj).1
      (fun x => simplexInterpolant_inverse M V hVM (q x))
  refine ⟨W.submatrix e id, ?_, ?_⟩
  · rw [hb]
    change W.submatrix e (Equiv.refl _) * U.submatrix (Equiv.refl _) e = 1
    rw [Matrix.submatrix_mul_equiv]
    exact (congrArg (fun W => W.submatrix e e) pair.1).trans (Matrix.submatrix_one_equiv e)
  · rw [hb, Matrix.submatrix_mul_equiv, pair.2]
    rfl

end Q484.Mixed
