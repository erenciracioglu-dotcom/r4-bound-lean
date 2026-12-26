module

public import FourTermBound.DVDFZCube

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open DI.Sample Tensor
variable [NeZero q]

abbrev Blocks (n m q : ℕ) := Mixing.Family (Group n q) m

def unpack (Y : Blocks n m q) : DI.Sample.Path n m :=
  (fun i j => liftZ (Y.2 j) i,liftZ Y.1)

def pack (q : ℕ) (A : DI.Sample.Path n m) : Blocks n m q :=
  (read q A.2,fun j => read q (fun i => A.1 i j))

lemma restore (Y : Blocks n m q) : pack q (unpack Y) = Y :=
  Prod.ext (read_lift _) (funext fun j => read_lift (Y.2 j))

lemma road_group (g : DI.Sample.Path n m → ℝ) :
    avg ((Fintype.piFinset fun _ : Fin n => cube m q) ×ˢ cube n q) g =
      avg univ (fun Y : Blocks n m q => g (unpack Y)) := by
  apply transport unpack _ (Function.LeftInverse.injective (g:=pack q) restore)
  · intro Y
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,lift_mem _⟩
    exact cube_mem.mpr fun j => cube_mem.mp (lift_mem (Y.2 j)) i
  simp only [Blocks,Mixing.Family,Group,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,card_product,Fintype.card_piFinset,cube_card,prod_const,card_univ,← pow_mul]
  rw [Nat.mul_comm n m,mul_comm]

def stretch (n m q D : ℕ) : Blocks n m q →+ Blocks n m q where
  toFun Y := (Y.1,D • Y.2)
  map_zero' := by simp
  map_add' := by intro Y Z; simp [smul_add]

omit [NeZero q] in
lemma zero_block (v : Group n q) : q • v = 0 := by
  ext i
  simp only [Pi.smul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Pi.zero_apply]

omit [NeZero q] in
lemma stretch_onto (hc : D.Coprime q) (n m : ℕ) : Function.Surjective (stretch n m q D) := by
  intro Y
  obtain ⟨v,hv⟩ := Mixing.solve hc (fun a : Fin m → Group n q => by
    ext j
    exact congrFun (zero_block (a j)) _) Y.2
  exact ⟨(Y.1,v),Prod.ext rfl hv⟩

lemma evaluation (D : ℕ) (Y : Blocks n m q) (t : Fin m → Fin q) :
    rems q ((unpack Y).2 + times D (motion (unpack Y).1 (liftF t))) =
      liftZ (Mixing.evaluate (Group n q) t (stretch n m q D Y)) := by
  rw [← lift_read]
  apply congrArg liftZ
  ext i
  simp only [read,unpack,liftZ,liftF,times,motion,stretch,Mixing.evaluate,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.add_apply,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    Int.cast_sum,ZMod.natCast_zmod_val,Finset.sum_apply,Pi.smul_apply,mul_sum]
  simp only [nsmul_eq_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring


end DF.Residues
end FourTerm
