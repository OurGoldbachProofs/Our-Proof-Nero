import Q484.JointCrystal.CurvePureTower
import Q484.JointCrystal.CurvePureGroup

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : WeierstrassCurve.Affine K} (d : CurveBetti E L)
attribute [local instance] weierstrassAction

def CurveBetti.finiteMatrix (N : ℕ) (hn : N ≠ 0) (g : L ≃ₐ[K] L) : Mat2 (ZMod N) :=
  pureBlock N (d.basis N hn) g 1

theorem CurveBetti.finiteAction (N : ℕ) (hn : N ≠ 0) (g : L ≃ₐ[K] L)
    (S : Mat2 (ZMod N)) :
    pureBlock N (d.basis N hn) g S = d.finiteMatrix N hn g * S := by
  let f := (Q484.Height.pureColumn N (d.basis N hn) g).toZModLinearMap N
  have he (j : Fin 2) : f (S 0 j,S 1 j) =
      S 0 j • f (1,0) + S 1 j • f (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Prod.ext <;> simp
  have hf (j : Fin 2) : Q484.Height.pureColumn N (d.basis N hn) g (S 0 j,S 1 j) =
      S 0 j • Q484.Height.pureColumn N (d.basis N hn) g (1,0) +
      S 1 j • Q484.Height.pureColumn N (d.basis N hn) g (0,1) := he j
  ext i j
  fin_cases i <;> simp [finiteMatrix,pureBlock,Matrix.mul_apply,Fin.sum_univ_two,hf] <;> ring

theorem CurveBetti.finiteMul (N : ℕ) (hn : N ≠ 0) (g h : L ≃ₐ[K] L) :
    d.finiteMatrix N hn (g*h) = d.finiteMatrix N hn g * d.finiteMatrix N hn h := by
  unfold finiteMatrix
  rw [pureBlock_mul, d.finiteAction N hn g]
  rfl

theorem CurveBetti.finiteReduce {N n : ℕ} (hn : n ≠ 0) (hN : N ≠ 0) (h : n ∣ N)
    (g : L ≃ₐ[K] L) :
    (ZMod.castHom h (ZMod n)).mapMatrix (d.finiteMatrix N hN g) = d.finiteMatrix n hn g := by
  change (pureBlock N (d.basis N hN) g 1).map (ZMod.castHom h (ZMod n)) = _
  rw [pureBlock_reduce h _ _ (d.compatible hN hn h)]
  change pureBlock n _ g ((ZMod.castHom h (ZMod n)).mapMatrix 1) = _
  rw [map_one]
  rfl

end
end Q484.JointCrystal
