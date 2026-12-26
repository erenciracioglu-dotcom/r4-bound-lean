module

public import FourTermBound.DVDALift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped Pointwise
namespace DG.Model
open Derivatives
variable {I : Box} {t b : ℝ} {k d m n : ℕ} {f : Padded I → ℂ}
  {A U : Finset (Padded I × Padded I)}

variable {S T : Finset (PairInt I.n)} {p q : PairInt I.n}

lemma Tiny.add {p q : PairInt I.n} (hp : Tiny I m p) (hq : Tiny I n q) :
    Tiny I (m+n) (p+q) := by
  constructor
  · intro i
    rw [Prod.fst_add,Pi.add_apply,Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans_lt (add_lt_add (hp.1 i) (hq.1 i))
  intro i
  rw [Prod.snd_add,Pi.add_apply,Nat.cast_add,add_mul]
  exact (abs_add_le _ _).trans_lt (add_lt_add (hp.2 i) (hq.2 i))

lemma Tiny.neg (hp : Tiny I m p) : Tiny I m (-p) := by
  simpa only [Tiny,Prod.fst_neg,Prod.snd_neg,Pi.neg_apply,abs_neg] using hp

lemma pad_short {x y : Pt I.n} (h : ∀ i, |(x-y) i| < (4:ℕ)*(I.H i:ℤ))
    (he : pad I x = pad I y) : x = y := by
  ext i
  apply pad_unique (m:=I.H i) (congrFun he i)
  apply (Nat.cast_lt (α:=ℤ)).mp
  rw [Int.natCast_natAbs,Nat.cast_mul]
  exact h i

lemma tiny_injective (h : Tiny I 4 (p-q)) (he : reduction I p = reduction I q) : p = q :=
  Prod.ext (pad_short h.1 (congrArg Prod.fst he)) (pad_short h.2 (congrArg Prod.snd he))

lemma Local.sum (h : Local I S) (hp : p ∈ S+S) (hq : q ∈ S+S) : Tiny I 2 (p-q) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hp
  obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_add.mp hq
  rw [add_sub_add_comm]
  exact (h a ha c hc).add (h b hb d hd)

lemma Local.inject_sum (h : Local I S) :
    Set.InjOn (reduction I) {p | p ∈ S+S} := by
  intro p hp q hq he
  have ht := h.sum hp hq
  have hu : Tiny I 4 (p-q) := by
    have hh (i) : (0:ℤ) < I.H i := by exact_mod_cast I.pos i
    constructor
    · intro i
      have ha := ht.1 i
      norm_num at ha ⊢
      linarith only [ha,hh i]
    intro i
    have ha := ht.2 i
    norm_num at ha ⊢
    linarith only [ha,hh i]
  exact tiny_injective hu he

lemma Local.difference (h : Local I S) (hp : p ∈ 2 • S - 2 • S) :
    Tiny I 2 p := by
  rw [two_nsmul] at hp
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hp
  exact h.sum ha hb

lemma Local.inject_diff (h : Local I S) :
    Set.InjOn (reduction I) {p | p ∈ 2 • S - 2 • S} := by
  intro p hp q hq he
  apply tiny_injective _ he
  rw [sub_eq_add_neg]
  exact (h.difference hp).add (h.difference hq).neg

end DG.Model
end FourTerm
