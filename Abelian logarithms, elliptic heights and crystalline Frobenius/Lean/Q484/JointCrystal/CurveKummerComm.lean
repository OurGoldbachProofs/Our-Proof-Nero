import Q484.Height.WeierstrassAdele
import Q484.Height.ProjectedCocycle

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
noncomputable section

variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]

def curveComm (s g : G) := s * g * (g * s)⁻¹

theorem curveComm_fix (p : ℕ) (s g : G)
    (hs : ∀ z : killedBy p A, s • z.val = -z.val)
    (hg : ∀ z : killedBy p A, g • z.val = z.val)
    (z : killedBy p A) : curveComm s g • z.val = z.val := by
  have e : (g * s)⁻¹ • z.val = -z.val := by
    rw [inv_smul_eq_iff, mul_smul, smul_neg, hs, neg_neg, hg]
  rw [curveComm, mul_smul, e, mul_smul, smul_neg, hg, smul_neg, hs, neg_neg]

theorem curveComm_diff (p : ℕ) (s g : G)
    (hs : ∀ z : killedBy p A, s • z.val = -z.val)
    (hg : ∀ z : killedBy p A, g • z.val = z.val)
    (P Q : A) (hq : p • Q = P) (fixed : ∀ h : G, h • P = P) :
    curveComm s g • Q - Q = -(g • Q - Q) - (g • Q - Q) := by
  have e := curveComm_fix p s g hs hg (divisionCocycle p P Q hq fixed (g*s))
  change curveComm s g • ((g*s) • Q - Q) = (g*s) • Q - Q at e
  have eq : curveComm s g * (g*s) = s*g := by rw [curveComm, mul_assoc, inv_mul_cancel, mul_one]
  rw [smul_sub, ← mul_smul, eq, mul_smul, mul_smul] at e
  have h₁ : s • (g • Q - Q) = -(g • Q - Q) := hs (divisionCocycle p P Q hq fixed g)
  have h₂ : g • (s • Q - Q) = s • Q - Q := hg (divisionCocycle p P Q hq fixed s)
  rw [smul_sub] at h₂
  calc
    _ = -(s • (g • Q) - curveComm s g • Q) + s • (g • Q) - Q := by abel
    _ = -(g • (s • Q) - g • Q) + s • (g • Q) - g • Q := by rw [e]; abel
    _ = s • (g • Q - Q) - (g • Q - Q) := by rw [h₂, smul_sub]; abel
    _ = _ := by rw [h₁]

theorem curveComm_second (p : ℕ) (s g : G)
    (hs : ∀ z : killedBy p A, s • z.val = z.val)
    (z : killedBy p A) : curveComm s g • z.val = z.val := by
  have e : (g * s)⁻¹ • z.val = g⁻¹ • z.val := by
    rw [inv_smul_eq_iff, mul_smul]
    have h : s • (g⁻¹ • z.val) = g⁻¹ • z.val := hs (torsionTranslate p g⁻¹ z)
    rw [h, smul_inv_smul]
  rw [curveComm, mul_smul, e, mul_smul, smul_inv_smul, hs]

end
end Q484.JointCrystal


