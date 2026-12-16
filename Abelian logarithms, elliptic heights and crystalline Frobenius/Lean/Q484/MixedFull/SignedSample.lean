import Q484.MixedFull.CharacterFrequency
import Q484.ChartPhysical.SignedBasis
import Q484.CompareFull.LocalModel

namespace Q484.Mixed
open Q484.CompareFull Q484.Smooth Q484.Arch Q484.FourierCut Q484.Stopping Q484.ChartPhysical
open scoped Classical
set_option maxHeartbeats 2000000
variable {G : Type} {d N : ℕ} [NeZero N]

def residuePoint (y : Fin d → ZMod N) : Fin d → Fin N :=
  fun i => ⟨(y i).val, (y i).val_lt⟩

noncomputable def frequencyEquiv (q : G → Fin d → ZMod N) (hq : Function.Bijective q) :
    G ≃ (Fin d → Fin N) :=
  (Equiv.ofBijective q hq).trans {
    toFun := residuePoint
    invFun := fun v i => ((v i).val : ZMod N)
    left_inv := by intro v; funext i; exact ZMod.natCast_zmod_val _
    right_inv := by
      intro v
      funext i
      apply Fin.ext
      exact (ZMod.val_natCast N (v i).val).trans (Nat.mod_eq_of_lt (v i).isLt) }

theorem residuePhase (y : Fin d → ZMod N) (b : Fin d → ℤ) :
    realPhase (gridPoint (residuePoint y)) b =
      ZMod.stdAddChar (dotProduct (fun i => (b i : ZMod N)) y) := by
  let n : ℤ := ∑ i, b i * ((y i).val : ℤ)
  have hn : dotProduct (fun i => (b i : ZMod N)) y = n • (1 : ZMod N) := by
    simp [dotProduct,n,zsmul_eq_mul]
  have h1 := divisionRoot_exp (N := N) (RingHom.id ℂ) (ZMod.stdAddChar (1 : ZMod N)) rfl
  rw [RingHom.id_apply] at h1
  rw [realPhase_gridPoint, hn, AddChar.map_zsmul_eq_zpow, h1, ← Complex.exp_int_mul]
  apply congrArg Complex.exp
  unfold n residuePoint
  push_cast
  ring

theorem signedSample [Group G] [Fintype G] (J : ℕ)
    (χ : G → G →* ℂˣ) (q : G → Fin d → ZMod N) (hq : Function.Bijective q)
    (y : G → Fin d → ZMod N)
    (hphase : ∀ x g, (χ x g : ℂ) = ZMod.stdAddChar (dotProduct (q x) (y g)))
    (M : Matrix (Fin d) (Fin d) ℂ) :
    let e := Equiv.prodCongr (Equiv.refl (JetIndex d J)) (frequencyEquiv q hq).symm
    signedColumns J (fun g => gridPoint (residuePoint (y g))) (symbolDirections M)
      (frequency (N := N) (fun a : JetIndex d J => a.val)) =
        (simplexSampleU (RingHom.id ℂ) χ J M q).submatrix id e := by
  intro e
  apply Matrix.ext
  rintro ⟨a,g⟩ ⟨b,x⟩
  let t := (frequencyEquiv q hq).symm x
  have ht (i : Fin d) : (q t i).val = (x i).val :=
    congrArg Fin.val (congrFun ((frequencyEquiv q hq).apply_symm_apply x) i)
  have hp : simplexP (RingHom.id ℂ) χ g t =
      realPhase (gridPoint (residuePoint (y g))) (frequency (fun a : JetIndex d J => a.val) (b,x)) := by
    change (χ t g : ℂ) = _
    rw [hphase,residuePhase]
    have hq' : (fun i => ((frequency (fun a : JetIndex d J => a.val) (b,x) i) : ZMod N)) = q t := by
      funext i
      simp only [frequency,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]
      rw [← ht, ZMod.natCast_zmod_val]
    rw [hq']
  have hz : complexSymbol (symbolDirections M) axisFrequency
      (frequency (fun a : JetIndex d J => a.val) (b,x)) = simplexNode M (q t) b := by
    rw [symbolDirections_mulVec, simplexNode]
    congr 1
    funext i
    simp [frequency,ht]
  change _ = simplexP (RingHom.id ℂ) χ g t * multiJetColumn J (simplexNode M (q t) b) a
  simp only [signedColumns, Matrix.of_apply, hp, hz, multiJetColumn, jetCoeff]

end Q484.Mixed
