import PrepMasterLimitSpec
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem grows_above {κ F b q n : M} {Q : ForcingPoset M} (s : LimitSpec κ F b)
    (vn : Valid κ (fstM (F ⬝ₘ n))) (hn : n ∈ₘ omegaM M) (vq : Valid κ (fstM q))
    (ext : Stronger (fstM q) b) (le : ple Q (sndM q) (sndM (F ⬝ₘ n))) :
    grows Q (F ⬝ₘ n) q := by
  obtain ⟨fn,ts,high,back⟩ := s.extendsEach n hn
  obtain ⟨ns,sub,_,_,_,reflect⟩ := ext
  have law := vq.2.2.1
  have top := vq.2.1.1
  have bound := ((law _ (ns _ s.valid.2.1.1)).2 _ top).1 sub
  have lt : height (F ⬝ₘ n) ∈ₘ height q := bound.1 _ high
  refine ⟨le,subM_trans fn ns,subM_trans ts sub,?_,lt,?_⟩
  · intro rev
    have h := ((law _ top).2 _ (ns _ (fn _ vn.2.1.1))).1 rev
    exact mem_irreflM _ (h.1 _ lt)
  · intro y hy small
    exact back _ (reflect _ hy (subM_trans small ts)) small

#print axioms grows_above
end E949.Prep.Code
