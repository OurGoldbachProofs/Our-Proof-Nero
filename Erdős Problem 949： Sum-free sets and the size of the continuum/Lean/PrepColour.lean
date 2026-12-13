import PrepColourBound

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
local notation "ω₁" => succCardM (omegaM M)

/-- Combine the countable-support colour data with the finite matrix.
The directional contributions at x use levels below its height. Taking
both directions keeps symmetry, also at points outside the index set. -/
theorem assemble {K : M} {ht b low d r : M → M} {g w : M → M → M}
    (hs : Double.HeightSpec K ht b low)
    (card : IsCardinalM K) (unc : omegaM M ∈ₘ K)
    (lim : ∀ μ, μ ∈ₘ K → IsInfCardinalM μ → succCardM μ ∈ₘ K)
    (power : CardLeM (funsM (omegaM M) K) K)
    (dg : DefFn2 M g) (hg : ∀ x, x ∈ₘ K → ∀ y, y ∈ₘ K → g x y ∈ₘ ω₁)
    (strong : Strong K (fun x y c => g x y = c))
    (dw : DefFn2 M w) (hw : ∀ x, x ∈ₘ K → ∀ y, y ∈ₘ K → w x y ∈ₘ ω₁)
    (late : Late K (fun x y c => w x y = c))
    (dd : DefFn1 M d) (dr : DefFn1 M r)
    (allowed : ∀ i, i ∈ₘ ω₁ → ∀ x, x ∈ₘ K → ∀ y, y ∈ₘ K →
        d (opairM i (opairM x y)) ∈ₘ ω₁ ∧ CardLeM (r (opairM i (opairM x y))) (omegaM M))
    (leaf : LeafHit K ht d r) :
    ∃ rank cover, Output K ht b low rank cover := by
  have count := Colour.countable_rank ht dd g w hs.heightMem hg hw
    (fun i hi x hx y hy => (allowed i hi x hx y hy).1)
  refine ⟨Colour.rank ht dd g w, Colour.cover ht dr, hs, card, unc, lim, power,
    Colour.def_rank ht dd g w hs.defHeight dg dw, Colour.def_cover ht dr hs.defHeight,
    Colour.symm_rank ht dd g w, Colour.symm_cover ht dr, count,
    fun x _ y _ => Colour.ge_height ht dd g w x y,
    fun x hx y hy _ => Colour.count_cover ht dr hs.heightMem
      (fun i hi a ha c hc => (allowed i hi a ha c hc).2) x hx y hy, ?_, ?_, ?_⟩
  · intro δ hδ f hf finite disjoint
    obtain ⟨i,hi,j,hj,lt,cross⟩ := strong δ hδ f hf finite disjoint
    refine ⟨i,hi,j,hj,lt,?_⟩
    intro x hx y hy
    obtain ⟨c,_,eq,big⟩ := cross x hx y hy
    have hX := (mem_powersetM.mp (appM_mem hf hi)) _ hx
    have hY := (mem_powersetM.mp (appM_mem hf hj)) _ hy
    exact ⟨_,count x hX y hY,rfl,Colour.ge_matrix ht dd g w x y δ (eq.symm ▸ big)⟩
  · intro lam E I B delta reg large sub eq size db ddelt bounded small blocks
    obtain ⟨bad,cnt,good⟩ := late lam E I B delta reg large sub eq size db ddelt bounded small blocks
    refine ⟨bad,cnt,?_⟩
    intro j hj ok
    obtain ⟨Y,subY,largeY,hit⟩ := good j hj ok
    refine ⟨Y,subY,largeY,?_⟩
    intro x hx
    refine ⟨(hit x hx).1,?_⟩
    intro y hy
    obtain ⟨c,eqc,le⟩ := (hit x hx).2 y hy
    refine ⟨_,rfl,?_⟩
    intro z hz
    exact Colour.ge_zero ht dd g w x y z (eqc.symm ▸ le z hz)
  · intro root sub finite
    obtain ⟨m,k,hm,hk,small,hit⟩ := leaf root sub finite
    refine ⟨m,k,hm,hk,small,?_⟩
    intro I J A B δ ki kj da db sa sb ba bb ha hb disjoint hδ
    obtain ⟨i,j,hi,hj,cross⟩ := hit I J A B δ ki kj da db sa sb ba bb ha hb disjoint hδ
    refine ⟨i,j,hi,hj,?_⟩
    intro x hx y hy
    have high := (ha i hi).2 x hx
    obtain ⟨inc,lt⟩ := cross x hx y hy
    exact ⟨fun z hz => Colour.covered ht dr high y z (inc z hz),_,
      rfl,Colour.ge_layer ht dd g w high y δ lt⟩

#print axioms assemble
end E949.Prep
