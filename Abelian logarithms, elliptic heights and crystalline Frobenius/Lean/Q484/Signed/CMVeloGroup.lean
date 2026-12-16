import Q484.Signed.CMVeloKernel
import Q484.Signed.SigmaVeloDegree

namespace Q484.Signed
open WeierstrassCurve.Affine Polynomial
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} (H : AddSubgroup W.Point) [Fintype H]

def veloU (t : K) := (veloMult H t : K) * veloSlope W t
def veloW (t : K) := if veloMult H t = 2 then 4 * veloCubic W t else 0

def veloA (c : K) := sigmaVeloA (fun t : veloXs H => t.val) (fun t => veloMult H t.val)
  c (fun t => veloU H t.val) (fun t => veloW H t.val)
def veloB (l : K) := sigmaVeloB (fun t : veloXs H => t.val) (fun t => veloMult H t.val) l

theorem velo_poles (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (t : veloXs H) :
    (veloMult H t.val = 1 ∧ veloU H t.val ≠ 0 ∧ veloW H t.val = 0) ∨
    (veloMult H t.val = 2 ∧ veloW H t.val ≠ 0) := by
  rcases sigma_velo_multiplicity H h1 h3 t.val t.property with ⟨e,h,_⟩ | ⟨e,h⟩
  · exact Or.inl ⟨e,by simp [veloU,e,h],by simp [veloW,e]⟩
  · exact Or.inr ⟨e,by simp [veloW,e,h]⟩

theorem velo_coprime (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (c l : K) (hl : l ≠ 0) :
    IsCoprime (veloA H c) (veloB H l) :=
  sigma_velo_coprime (fun t : veloXs H => t.val) (fun t => veloMult H t.val)
    c (fun t => veloU H t.val) (fun t => veloW H t.val) l Subtype.val_injective
    (velo_poles H h1 h3) hl

theorem velo_degree (c l : K) :
    (veloA H c).Monic ∧ (veloA H c).natDegree = Fintype.card H ∧
    (veloB H l).natDegree < (veloA H c).natDegree := by
  obtain ⟨hm,hd,hb⟩ := sigma_velo_degree (fun t : veloXs H => t.val)
    (fun t => veloMult H t.val) c (fun t => veloU H t.val) (fun t => veloW H t.val) l
  refine ⟨hm,hd.trans ?_,hb⟩
  rw [Finset.sum_coe_sort (veloXs H) (veloMult H)]
  unfold veloMult veloXs
  rw [← Finset.card_eq_sum_card_image (fun P : H => sigmaPointX (P : W.Point)),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hp := Fintype.card_pos (α := H)
  omega

theorem velo_group_sum (f : K → K) :
    (∑ P ∈ (Finset.univ : Finset H).erase 0, f (sigmaPointX (P : W.Point))) =
    ∑ t : veloXs H, (veloMult H t.val : K) * f t.val := by
  have hm : ∀ P ∈ (Finset.univ : Finset H).erase 0,
      sigmaPointX (P : W.Point) ∈ veloXs H := fun P hp => Finset.mem_image_of_mem _ hp
  rw [← Finset.sum_fiberwise_of_maps_to' (g := fun P : H => sigmaPointX (P : W.Point)) hm f,
    ← Finset.sum_coe_sort]
  simp only [Finset.sum_const,nsmul_eq_mul,veloMult]

theorem velo_group_prod (x : K) :
    (∏ P ∈ (Finset.univ : Finset H).erase 0, (x-sigmaPointX (P : W.Point))) =
    ∏ t : veloXs H, (x-t.val)^veloMult H t.val := by
  have hm : ∀ P ∈ (Finset.univ : Finset H).erase 0,
      sigmaPointX (P : W.Point) ∈ veloXs H := fun P hp => Finset.mem_image_of_mem _ hp
  rw [← Finset.prod_fiberwise_of_maps_to' (g := fun P : H => sigmaPointX (P : W.Point)) hm
    (fun z => x-z), ← Finset.prod_coe_sort]
  simp only [Finset.prod_const,veloMult]

set_option maxHeartbeats 1000000 in
theorem sigma_velo_group (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (c l x : K)
    (hx : ∀ t : veloXs H, x ≠ t.val) :
    (x+c+∑ P ∈ (Finset.univ : Finset H).erase 0,
      (x-(2*veloSlope W x*(x-sigmaPointX (P : W.Point))-4*veloCubic W x)/
        (2*(x-sigmaPointX (P : W.Point))^2)-sigmaPointX (P : W.Point)))/l^2 =
      (veloA H c).eval x / (veloB H l).eval x := by
  have he (t : veloXs H) : 0 < veloMult H t.val := by
    rcases velo_poles H h1 h3 t with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  rw [veloA,veloB,sigma_velo_eval _ _ _ _ _ _ _ hx he,
    velo_group_sum H (fun t => x-(2*veloSlope W x*(x-t)-4*veloCubic W x)/(2*(x-t)^2)-t)]
  refine congrArg (fun z => (x+c+z)/l^2) ?_
  apply Finset.sum_congr rfl
  intro t _
  rw [sigma_velo_expand W x t.val (hx t)]
  rcases sigma_velo_multiplicity H h1 h3 t.val t.property with ⟨e,_,h⟩ | ⟨e,_⟩
  · simp [veloU,veloW,e,h]
  · simp only [veloU,veloW,e,if_true,Nat.cast_ofNat]
    ring

end
end Q484.Signed


