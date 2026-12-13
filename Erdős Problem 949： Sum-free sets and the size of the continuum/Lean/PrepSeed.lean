import PrepMasterResponse
import PrepMasterEncode
import PrepMasterSucc
import PrepMorassReverse
import PrepProduct

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

noncomputable def states (κ : M) (Q : ForcingPoset M) (p : M) :=
  sepM (prodPoset (poset κ) Q).P
    ((Def1.of_def2_right p (def2_ple (prodPoset (poset κ) Q))).and
      (Def1.comp_fn defFn1_fstM (valid_def κ)))

theorem mem_states {κ : M} (Q : ForcingPoset M) {p a : M} :
    a ∈ₘ states κ Q p ↔ a ∈ₘ (prodPoset (poset κ) Q).P ∧
      ple (prodPoset (poset κ) Q) a p ∧ Valid κ (fstM a) := mem_sepM _

private theorem empty_condition (κ : M) : ∃ a, Valid κ a := by
  let o := emptyM M
  let t := opairM o (Order.succ (⊥ : Level M)).val
  have pos : emptyM M ∈ₘ (Order.succ (⊥ : Level M)).val := Order.lt_succ (⊥ : Level M)
  have ct : t ∈ₘ (powersetM κ ×ₘ succCardM (omegaM M)) :=
    opairM_mem_prodM.mpr ⟨mem_powersetM.mpr (emptyM_sub _),Level.property _⟩
  have only : ∀ z, z ∈ₘ pairM t t → z = t := by
    intro z hz
    exact (mem_pairM.mp hz).elim id id
  have en : ∀ z, ¬ z ∈ₘ o := notMem_emptyM
  have ft : fstM t = o := fstM_opairM _ _
  have st : sndM t = (Order.succ (⊥ : Level M)).val := sndM_opairM _ _
  refine ⟨pack (pairM t t) t o o o,?_,?_,?_,?_⟩
  · unfold pack universeM
    simp only [opairM_mem_prodM,mem_powersetM]
    exact ⟨fun z hz => (only z hz).symm ▸ ct,ct,emptyM_sub _,emptyM_sub _,emptyM_sub _⟩
  · simp only [pattern,pack_top,pack_node,pack_vert,pack_side,ft]
    exact ⟨mem_pairM.mpr (.inl rfl),fun z hz => by rw [only z hz,ft]; exact subM_refl _,
      emptyM_sub _,emptyM_sub _,CH.countable_singleton _,cardLeM_of_subM (emptyM_sub _),
      isFiniteM_empty,isFiniteM_empty⟩
  · rw [pack_node]
    intro a ha
    rw [only _ ha,st]
    refine ⟨pos,?_⟩
    intro b hb
    rw [only _ hb,st]
    exact ⟨fun h => ⟨subM_refl _,fun hn => (hn h).elim⟩,fun h => (mem_irreflM _ h).elim⟩
  · simp only [paint,pack_edge,pack_vert,pack_side,pack_top]
    have nd : ∀ z, ¬ z ∈ₘ domM o := by
      intro z hz
      obtain ⟨v,hv⟩ := mem_domM.mp hz
      exact en _ hv
    exact ⟨⟨emptyM_sub _,fun z hz => (nd z hz).elim⟩,
      fun i j => ⟨fun h => (nd _ h).elim,fun h => (en i h.1).elim⟩,fun a ha => (en a ha).elim⟩

private theorem insert_small {X : M} (u : M) (ct : CardLeM X (omegaM M)) :
    CardLeM (insertM u X) (omegaM M) := by
  have eq : insertM u X = pairM u u ∪ₘ X := by
    apply extM
    intro z
    simp only [mem_insertM,mem_unionM,mem_pairM,or_self]
  rw [eq]
  exact cardLeM_union ⟨omegaM_isCardinal,subM_refl _⟩ (CH.countable_singleton _) ct

theorem grow_condition {κ p : M} (large : ¬ CardLeM κ (omegaM M))
    (v : Valid κ p) (d : Level M) :
    ∃ q, Valid κ q ∧ Stronger q p ∧ ¬ fstM (topCode q) ⊆ₘ fstM (topCode p) ∧
      sndM (topCode p) ∈ₘ sndM (topCode q) ∧ d.val ∈ₘ sndM (topCode q) := by
  obtain ⟨X,r,hx,ht⟩ := v.top_mem
  obtain ⟨_,bound,verts,side,cn,ct,fv,fs⟩ := v.2.1
  rw [ht,fstM_opairM] at bound verts ct
  obtain ⟨i,hi,ni⟩ : ∃ i, i ∈ₘ κ ∧ ¬ i ∈ₘ X := by
    by_contra! h
    exact large (cardLeM_trans (cardLeM_of_subM h) ct)
  obtain ⟨u,hu⟩ := exists_gt (max r d)
  have ru : r < u := (le_max_left _ _).trans_lt hu
  have du : d < u := (le_max_right _ _).trans_lt hu
  let Y := insertM i X
  let t := opairM Y u.val
  let n := insertM t (nodeCode p)
  have xy : X ⊆ₘ Y := fun _ h => mem_insertM.mpr (.inr h)
  have yx : ¬ Y ⊆ₘ X := fun h => ni (h _ (mem_insertM.mpr (.inl rfl)))
  have yk : Y ⊆ₘ κ := by
    intro j hj
    rcases mem_insertM.mp hj with rfl|h
    · exact hi
    · exact hx _ h
  have tm : t ∈ₘ (powersetM κ ×ₘ succCardM (omegaM M)) :=
    opairM_mem_prodM.mpr ⟨mem_powersetM.mpr yk,u.property⟩
  have sub : nodeCode p ⊆ₘ n := fun _ h => mem_insertM.mpr (.inr h)
  have bd : Bounded κ n := by
    intro a ha
    rcases mem_insertM.mp ha with rfl|h
    · exact tm
    · exact v.parts.2.1 _ h
  have gd : Good (nodes n) := by
    unfold n t
    rw [nodes_insert]
    have htop := v.greatest ht
    apply (v.good.cap (points Y,u) (bot_le.trans_lt ru) _).1
    intro a ha
    have ax := htop.2 _ ha
    exact ⟨⟨ax.trans (points_sub.mpr xy),fun y => yx (points_sub.mp (y.trans ax))⟩,
      (v.good.mono _ ha _ htop.1 ax).trans_lt ru⟩
  have ft : fstM t = Y := fstM_opairM _ _
  have st : sndM t = u.val := sndM_opairM _ _
  refine ⟨pack n t (vertCode p) (sideCode p) (edgeCode p),⟨?_,?_,?_,?_⟩,?_⟩
  · unfold pack universeM
    simp only [opairM_mem_prodM,mem_powersetM]
    exact ⟨bd,tm,v.parts.2.2.2⟩
  · simp only [pattern,pack_top,pack_node,pack_vert,pack_side,ft]
    refine ⟨mem_insertM.mpr (.inl rfl),?_,subM_trans verts xy,subM_trans side sub,
      insert_small _ cn,insert_small _ ct,fv,fs⟩
    intro a ha
    rcases mem_insertM.mp ha with rfl|h
    · rw [ft]; exact subM_refl _
    · exact subM_trans (bound _ h) xy
  · rw [pack_node]
    exact laws_of_good bd gd
  · simp only [paint,pack_edge,pack_vert,pack_side,pack_top,st]
    refine ⟨v.2.2.2.1,v.2.2.2.2.1,?_⟩
    intro a ha
    obtain ⟨h₁,h₂,h₃⟩ := v.2.2.2.2.2 _ ha
    rw [ht,sndM_opairM] at h₂
    exact ⟨h₁,u.ord.1 _ ru _ h₂,h₃⟩
  · simp only [Stronger,pack_top,pack_node,pack_vert,pack_side,pack_edge,ht,ft,st,
      fstM_opairM,sndM_opairM]
    refine ⟨⟨sub,xy,subM_refl _,subM_refl _,subM_refl _,?_⟩,yx,ru,du⟩
    intro a ha h
    rcases mem_insertM.mp ha with rfl|h'
    · rw [ft] at h; exact (yx h).elim
    · exact h'

theorem seed_growth {κ : M} (Q : ForcingPoset M) (large : ¬ CardLeM κ (omegaM M))
    (p : M) (hp : p ∈ₘ (prodPoset (poset κ) Q).P) (d : Level M) :
    (∃ a, a ∈ₘ states κ Q p ∧ (Order.succ d).val ∈ₘ height a) ∧
    ∀ a, a ∈ₘ states κ Q p → ∃ b, b ∈ₘ states κ Q p ∧ grows Q a b := by
  constructor
  · obtain ⟨x,hx,y,hy,rfl⟩ := mem_prodM.mp hp
    obtain ⟨a,va,le⟩ : ∃ a, Valid κ a ∧ ple (poset κ) a x := by
      rcases mem_poset.mp hx with rfl|v
      · obtain ⟨z,v⟩ := empty_condition κ
        exact ⟨z,v,ple_poset.mpr ⟨⟨mem_poset.mpr (.inr v),hx⟩,.inl rfl⟩⟩
      · exact ⟨x,v,ple_refl _ hx⟩
    obtain ⟨b,vb,hb,_,_,big⟩ := grow_condition large va (Order.succ d)
    have bm := mem_poset.mpr (.inr vb)
    have ba : ple (poset κ) b a :=
      ple_poset.mpr ⟨⟨bm,mem_poset.mpr (.inr va)⟩,.inr ⟨vb.ne_empty,hb⟩⟩
    refine ⟨opairM b y,(mem_states Q).mpr ⟨opairM_mem_prodM.mpr ⟨bm,hy⟩,
      ple_prodPoset_iff.mpr ⟨ple_trans _ ba le,ple_refl _ hy⟩,?_⟩,?_⟩
    · rwa [fstM_opairM]
    · rwa [height,fstM_opairM]
  · intro a ha
    obtain ⟨ma,ap,va⟩ := (mem_states Q).mp ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prodM.mp ma
    rw [fstM_opairM] at va
    obtain ⟨b,vb,hb,ne,lt,_⟩ := grow_condition large va d
    have bm := mem_poset.mpr (.inr vb)
    have bx : ple (poset κ) b x :=
      ple_poset.mpr ⟨⟨bm,hx⟩,.inr ⟨vb.ne_empty,hb⟩⟩
    refine ⟨opairM b y,(mem_states Q).mpr ⟨opairM_mem_prodM.mpr ⟨bm,hy⟩,
      ple_trans _ (ple_prodPoset_iff.mpr ⟨bx,ple_refl _ hy⟩) ap,?_⟩,?_⟩
    · rwa [fstM_opairM]
    · simp only [grows,family,topSet,height,fstM_opairM,sndM_opairM]
      exact ⟨ple_refl _ hy,hb.1,hb.2.1,ne,lt,hb.2.2.2.2.2⟩

#print axioms seed_growth
end E949.Prep.Code
