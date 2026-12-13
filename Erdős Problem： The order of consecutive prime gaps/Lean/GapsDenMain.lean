import GapsDenConfig
import GapsDenUniform
import GapsDenMass
import GapsDenAsymptotic
import GapsDenCount
open Finset Filter
open scoped Classical
namespace Gaps.Density
def EventEstimates (K : ℕ) : Prop :=
  ∃ a C D : ℝ, 0 < a ∧ 0 < C ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
  ∀ y : ℕ, 0 < y → (y:ℝ) ≤ Real.log N →
  ∃ (A : Finset ℕ → ℝ) (w : Finset ℕ → ℕ → ℝ),
    (∀ U, 0 ≤ A U) ∧
    (∀ d ≤ 2*K, ∑ U ∈ (range (y+1)).powersetCard d, A U ≤ D * (y:ℝ)^d) ∧
    (∀ H, Eligible K y H → ∀ n ∈ Ioc N (2*N), 0 ≤ w H n) ∧
    (∀ H, Eligible K y H → ∀ h : Fin K → ℕ, StrictMono h → H = univ.image h →
      ∀ parts : Fin 100 → Finset (Fin K), (∀ i, (parts i).card * 100 = K) →
        (∀ i, ∃! j, i ∈ parts j) → a*N / Real.log N ^ K ≤
          ∑ n ∈ Ioc N (2*N), if TwoBlocks 3 parts (selected h n) then w H n else 0) ∧
    (∀ H, Eligible K y H → ∀ H', Eligible K y H' →
      ∑ n ∈ Ioc N (2*N), w H n * w H' n ≤
      C * N * A (H ∪ H') / Real.log N ^ (H ∪ H').card) ∧
    (∀ H, Eligible K y H → ∀ t ∈ range (y+1) \ H, ∑ n ∈ Ioc N (2*N),
      (if Nat.Prime (n+t) then w H n else 0) ≤ C * N * A (insert t H) / Real.log N ^ (K+1))


set_option maxRecDepth 6000 in
set_option maxHeartbeats 1100000 in
theorem density {B : ℕ} (hB : 0 < B) (est : EventEstimates (100*B))
    {R α : ℝ} (hR : 1 < R) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ π : Equiv.Perm (Fin 3),
      c * N / Real.log N ≤ (((Ioc N (2*N)).filter (Good R π (c * Real.log N) (α * Real.log N))).card : ℝ) := by
  obtain ⟨a,C,D,ha,hC,hD,e⟩ := est
  apply uniform_density
  intro π
  obtain ⟨x,d,hx,hd,h⟩ := configurations hB hR π
  obtain ⟨Y,configs⟩ := eventually_atTop.1 h
  let K := 100*B
  let b : ℝ := (K+1:ℝ)*C*D
  let u : ℝ := ((2*K+1:ℕ):ℝ)*3^(2*K)*C*D
  have hb : 0 < b := by unfold b; positivity
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨η,he,small⟩ := asymptotic_window (mul_pos hx ha) hb hα K Y
  let δ := (x*a/2 * η^K)^2/u
  have hp : 0 < δ := by unfold δ; positivity
  let c := min (δ/4) (d*η)
  refine ⟨c,by unfold c; positivity,?_⟩
  filter_upwards [small,e,count_threshold δ hp,eventually_gt_atTop 0] with N hy est hc hN
  obtain ⟨y,hy,yp,hl,yl,ya,ee,loss⟩ := hy
  obtain ⟨S,card,H⟩ := configs y hy
  obtain ⟨A,w,pos,mean,nn,events,overlap,extra⟩ := est y yp yl
  have elig (U) (mem : U ∈ S) : Eligible K y U := by
    obtain ⟨sub,h,m,eq,ad,_⟩ := H U mem
    exact ⟨sub,h,m,eq,ad⟩
  have sq := second_bound hC.le hD.le hl yl S A w (fun U hu => (elig U hu).1)
    pos mean (fun U hU V hV => overlap U (elig U hU) V (elig V hV))
  have cost := extra_bound hC.le hD.le hl S A w (fun U hu => (elig U hu).1)
    pos (mean (K+1) (by unfold K; omega)) (fun U hU => extra U (elig U hU))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show c ≤ δ/4 from min_le_left _ _) (Nat.cast_nonneg N)) hl.le).trans ?_
  apply count_starts _ N δ hc.1 hc.2
  refine successful (fun U hU => nn U (elig U hU)) _ hu ?_ cost sq (by positivity)
    (mass_bound hx ha he hl ee card loss) hN
  intro U hU
  obtain ⟨sub,h,m,eq,_,parts,sz,part,hit⟩ := H U hU
  refine ⟨fun n => TwoBlocks 3 parts (selected h n),?_,?_⟩
  · apply (events U (elig U hU) h m eq parts sz part).trans
    apply sum_le_sum
    intro n hn
    by_cases hh : TwoBlocks 3 parts (selected h n) <;> simp [hh]
  intro n ok clean
  have clean' : Clean h n := by
    intro t ht hprime
    have small : univ.sup h ≤ y := Finset.sup_le fun i hi =>
      Nat.le_of_lt_succ (mem_range.mp ((mem_powersetCard.mp sub).1
        (by rw [eq]; exact mem_image.mpr ⟨i,hi,rfl⟩)))
    simpa [eq] using clean t (ht.trans small) hprime
  obtain ⟨p,lo,hi,dv,r,o,s,minGap,span⟩ := hit n clean' ok
  refine ⟨p,lo,?_,dv,r,o,s,?_,span.trans ya⟩
  · exact (show (p:ℝ) ≤ n + (y:ℝ) by exact_mod_cast hi).trans (by gcongr)
  · intro i
    apply lt_of_le_of_lt _ (minGap i)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hl.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ee hd.le)
#print axioms density
end Gaps.Density
