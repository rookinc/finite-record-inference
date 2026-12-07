-- What Must an Instrument Remember? Exact Historical Inference from a Finite Record
-- Foundations of Science • Online Resource 1
-- Scott Allen Cave
-- Matsqui Territory — Abbotsford, British Columbia, Canada
-- Scott@rook.ca

import TransportColour
import Init.Data.Vector.Lemmas

/-!
Decision problems for explicitly listed positions and successors. We reduce to the
standard SAT and existential-universal Boolean formula problems. Variable names
are bounded tuples of indices. All comprehensions below traverse explicit tables.
-/
namespace HistoricalRecovery.Design
abbrev V (n : Nat) := Fin n
private def vertices (n : Nat) := List.ofFn (fun v : V n => v)
private theorem listed (v : V n) : v ∈ vertices n := by
  simp [vertices, List.mem_iff_getElem, List.getElem_ofFn]
  exact ⟨v.val, v.isLt, rfl⟩

/-- A polynomial Boolean certificate provides one region and one local colouring
per root. Its region must contain that root and be closed along undirected edges. -/
inductive Field where | region | low | high deriving DecidableEq
abbrev CertVar (n : Nat) := V n × V n × Field

inductive Formula (α : Type) where
  | const (b : Bool)
  | var (a : α)
  | neg (x : Formula α)
  | conj (x y : Formula α)
  deriving Inhabited

namespace Formula
def eval (v : α → Bool) : Formula α → Bool
  | .const b => b
  | .var a => v a
  | .neg a => !(eval v a)
  | .conj a b => eval v a && eval v b

def size : Formula α → Nat
  | .const _ | .var _ => 1
  | .neg a => 1 + size a
  | .conj a b => 1 + size a + size b

def imp (a b : Formula α) := neg (conj a (neg b))
def eqv (a b : Formula α) := conj (imp a b) (imp b a)
def all (xs : List β) (p : β → Formula α) :=
  xs.foldr (fun x tail => conj (p x) tail) (const true)

@[simp] theorem eval_all (v : α → Bool) (xs : List β) (p : β → Formula α) :
    eval v (all xs p) = true ↔ ∀ x ∈ xs, eval v (p x) = true := by
  induction xs with
  | nil => simp [all,eval]
  | cons x xs ih =>
    change (eval v (p x) && eval v (all xs p)) = true ↔ _
    simp [ih]
@[simp] theorem eval_imp (v : α → Bool) (a b : Formula α) :
    eval v (imp a b) = true ↔ (eval v a = true → eval v b = true) := by
  cases h : eval v a <;> cases k : eval v b <;> simp [imp,eval,h,k]
@[simp] theorem eval_eqv (v : α → Bool) (a b : Formula α) :
    eval v (eqv a b) = true ↔ eval v a = eval v b := by
  cases h : eval v a <;> cases k : eval v b <;> simp [eqv,imp,eval,h,k]

theorem size_all (xs : List β) (p : β → Formula α) (b : Nat)
    (bound : ∀ x, (p x).size ≤ b) : (all xs p).size ≤ 1 + xs.length * (1+b) := by
  induction xs with
  | nil => simp [all,size]
  | cons x xs ih =>
    change 1 + (p x).size + (all xs p).size ≤ _
    simp only [List.length_cons,Nat.succ_mul]
    have := bound x
    omega
end Formula
open Formula

private def each (n : Nat) (p : V n → Formula α) := all (vertices n) p
@[simp] private theorem eval_each (v : α → Bool) (p : V n → Formula α) :
    eval v (each n p) = true ↔ ∀ x, eval v (p x) = true :=
  (eval_all ..).trans ⟨fun h x => h x (listed x), fun h x _ => h x⟩

private def bit (key : CertVar n → α) (r s : V n) (b : Field) := var (key (r,s,b))
private def different (key : CertVar n → α) (r s t : V n) : Formula α :=
  neg (conj (eqv (bit key r s .low) (bit key r t .low))
            (eqv (bit key r s .high) (bit key r t .high)))
private def rules (key : CertVar n → α) (f : V n → V n) : Formula α :=
  each n fun r => conj (bit key r r .region) (each n fun s =>
    conj (eqv (bit key r s .region) (bit key r (f s) .region))
         (neg (conj (bit key r s .low) (bit key r s .high))))
private def separate (key : CertVar n → α) (r s t : V n) : Formula α :=
  if s = t then const true else
    imp (conj (bit key r s .region) (bit key r t .region)) (different key r s t)

private def Bits (a : CertVar n → Bool) (r s : V n) := (a (r,s,.low), a (r,s,.high))
private def Valid (a : CertVar n → Bool) (f : V n → V n) :=
  ∀ r, a (r,r,.region) = true ∧ ∀ s,
    a (r,s,.region) = a (r,f s,.region) ∧ ¬ Bits a r s = (true,true)
private def Apart (a : CertVar n → Bool) (r s t : V n) : Prop :=
  s ≠ t → a (r,s,.region) = true → a (r,t,.region) = true → Bits a r s ≠ Bits a r t

private theorem rules_spec (v : α → Bool) (key : CertVar n → α) (f : V n → V n) :
    eval v (rules key f) = true ↔ Valid (v ∘ key) f := by
  simp only [rules,eval_each,eval,Bool.and_eq_true,eval_eqv,bit,Bool.not_eq_true',
    Valid,Bits,Function.comp_apply,Prod.mk.injEq]
  simp [Bool.and_eq_false_iff]
private theorem separate_spec (v : α → Bool) (key : CertVar n → α) (r s t : V n) :
    eval v (separate key r s t) = true ↔ Apart (v ∘ key) r s t := by
  by_cases e : s = t
  · simp [separate,e,Apart,eval]
  · simp only [separate,if_neg e,eval_imp,eval,Bool.and_eq_true,bit,Apart,
      Ne, Bits,Function.comp_apply,Prod.mk.injEq]
    simp [different,eval,eqv,imp,bit] at *
    cases v (key (r,s,.low)) <;> cases v (key (r,s,.high)) <;>
      cases v (key (r,t,.low)) <;> cases v (key (r,t,.high)) <;> simp_all

private def decode (p : Bool × Bool) : Fin 3 :=
  if p.1 then 1 else if p.2 then 2 else 0
private theorem decode_inj (p q : Bool × Bool)
    (hp : p ≠ (true,true)) (hq : q ≠ (true,true)) (e : decode p = decode q) : p = q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [decode]
private def Feasible (f : V n → V n) (A : V n → Z → Prop) :=
  CanReadStart f A (0 : Fin 3)

private theorem certificate_iff (f : V n → V n) (A : V n → Z → Prop) :
    Feasible f A ↔ ∃ a, Valid a f ∧ ∀ r s t z, A s z → A t z → Apart a r s t := by
  classical
  rw [Feasible, recorder_iff_component_colours f A (vertices n) listed]
  constructor
  · intro h
    let c := fun r => (h r).choose
    let a : CertVar n → Bool := fun (r,s,b) => match b with
      | .region => decide (Connected f r s)
      | .low => decide (c r s = 1)
      | .high => decide (c r s = 2)
    refine ⟨a,?_,?_⟩
    · intro r
      refine ⟨by simp [a,Connected.refl],fun s => ⟨?_,?_⟩⟩
      · simp only [a,decide_eq_decide]
        exact ⟨Connected.forward,Connected.backward⟩
      · simp [Bits,a]; intro e; rw [e]; decide
    · intro r s t z hs ht ne rs rt eq
      have cs : Connected f r s := of_decide_eq_true rs
      have ct : Connected f r t := of_decide_eq_true rt
      apply ne
      apply (h r).choose_spec s t z cs ct hs ht
      change (decide (c r s = 1),decide (c r s = 2)) =
        (decide (c r t = 1),decide (c r t = 2)) at eq
      have he := Prod.mk.inj eq
      simp only [decide_eq_decide] at he
      change c r s = c r t
      have h₁ := (c r s).isLt
      have h₂ := (c r t).isLt
      simp only [Fin.ext_iff] at he ⊢
      omega
  · rintro ⟨a,ok,apart⟩ r
    have inside {s} (h : Connected f r s) : a (r,s,.region) = true := by
      induction h with
      | refl => exact (ok r).1
      | forward _ ih => exact ((ok r).2 _).1.symm.trans ih
      | backward _ ih => exact ((ok r).2 _).1.trans ih
    refine ⟨fun s => decode (Bits a r s), ?_⟩
    intro s t z cs ct hs ht same
    by_cases e : s = t
    · exact e
    · exact False.elim (apart r s t z hs ht e (inside cs) (inside ct)
        (decode_inj _ _ ((ok r).2 s).2 ((ok r).2 t).2 same))

/-- The list contains the allowed (start,label) incidences, with repetitions allowed. -/
def explicitSAT [DecidableEq Z] (f : V n → V n) (rows : List (V n × Z)) :
    Formula (CertVar n) :=
  conj (rules id f) (each n fun r => all rows fun a => all rows fun b =>
    if a.2 = b.2 then separate id r a.1 b.1 else const true)

theorem explicit_reduction_to_SAT [DecidableEq Z] (f : V n → V n) (rows : List (V n × Z)) :
    CanReadStart f (fun s z => (s,z) ∈ rows) (0 : Fin 3) ↔
      ∃ a, eval a (explicitSAT f rows) = true := by
  change Feasible f _ ↔ _
  rw [certificate_iff]
  apply exists_congr
  intro a
  simp only [explicitSAT, eval,Bool.and_eq_true,rules_spec,eval_each,eval_all]
  apply and_congr_right
  intro _
  constructor
  · intro h r ⟨s,z⟩ hs ⟨t,w⟩ ht
    by_cases e : z = w
    · subst w; simpa [separate_spec] using h r s t z hs ht
    · simp [e,eval]
  · intro h r s t z hs ht
    simpa [separate_spec] using h r (s,z) hs (t,z) ht

private theorem each_size (p : V n → Formula α) {b} (h : ∀ x, (p x).size ≤ b) :
    (each n p).size ≤ 1+n*(1+b) := by simpa [each,vertices] using size_all (vertices n) p b h
private theorem rules_size (key : CertVar n → α) (f : V n → V n) :
    (rules key f).size ≤ 1+n*(1+(3+n*17)) := by
  apply Nat.le_trans (each_size (b := 3+n*17) _ ?_); exact Nat.le_refl _
  intro r
  have h := each_size (n:=n) (b:=16) (fun s =>
    conj (eqv (bit key r s .region) (bit key r (f s) .region))
         (neg (conj (bit key r s .low) (bit key r s .high)))) (fun _ => by simp [eqv,imp,bit,size])
  change 1+1+_ ≤ _
  omega
private theorem sep_size (key : CertVar n → α) (r s t : V n) :
    (separate key r s t).size ≤ 31 := by
  unfold separate
  split <;> simp [different,eqv,imp,bit,size]

/-- Matrix size in Boolean syntax nodes. The witness has three bits per ordered
pair of states. The constructor scans pairs of listed incidences for each root. -/
theorem explicit_matrix_bound [DecidableEq Z] (f : V n → V n) (rows : List (V n × Z)) :
    (explicitSAT f rows).size ≤ 1+(1+n*(1+(3+n*17))) +
      (1+n*(1+(1+rows.length*(1+(1+rows.length*32))))) := by
  apply Nat.add_le_add (Nat.add_le_add_left (rules_size id f) 1)
  apply each_size
  intro r
  apply size_all
  intro a
  apply size_all (b := 31)
  intro b
  split
  · apply sep_size
  · simp [size]

/-- Polynomial reduction from loopless edge-list graphs; private labels make
isolated vertices lawful. An edge label is its ordered pair in the edge list. -/
abbrev Edge (n : Nat) := V n × V n
abbrev EdgeLabel (n : Nat) := Sum (V n) (Edge n)
private def edgeRows (e : Edge n) : List (V n × EdgeLabel n) :=
  [(e.1,.inr e),(e.2,.inr e)]
def graphRows (edges : List (Edge n)) : List (V n × EdgeLabel n) :=
  (vertices n).map (fun s => (s,.inl s)) ++ edges.flatMap edgeRows

theorem graph_rows_count (edges : List (Edge n)) :
    (graphRows edges).length = n+2*edges.length := by
  have h : (edges.flatMap edgeRows).length = 2*edges.length := by
    induction edges with
    | nil => rfl
    | cons e es ih => simp [edgeRows,List.flatMap_cons] at ih ⊢; omega
  simp [graphRows,vertices,h]

/-- A constant successor, one row per vertex and two per edge. Three-colourability
of an arbitrary nonempty simple graph is equivalent to the resulting instance. -/
theorem graph_three_colour_reduction (v : V n) (edges : List (Edge n))
    (loopless : ∀ e ∈ edges, e.1 ≠ e.2) :
    (∃ c : V n → Fin 3, ∀ e ∈ edges, c e.1 ≠ c e.2) ↔
    CanReadStart (fun _ => v) (fun s z => (s,z) ∈ graphRows edges) (0 : Fin 3) := by
  rw [recorder_iff_colour _ _ _ v (fun _ => 1) (fun _ => rfl)]
  apply exists_congr
  intro c
  have priv (s t : V n) : (s,Sum.inl t) ∈ graphRows edges ↔ s = t := by
    simp [graphRows,edgeRows,listed]
  have shared (s : V n) (e : Edge n) : (s,Sum.inr e) ∈ graphRows edges ↔
      e ∈ edges ∧ (s = e.1 ∨ s = e.2) := by
    simp only [graphRows,List.mem_append,List.mem_map,List.mem_flatMap,edgeRows,
      List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq]
    constructor
    · rintro (⟨x,_,_,impossible⟩ | ⟨p,hp,he⟩)
      · cases impossible
      · rcases he with ⟨hs,ep⟩ | ⟨hs,ep⟩ <;> subst e <;> simp_all
    · rintro ⟨hp,hs⟩
      right; exact ⟨e,hp,by simpa [eq_comm] using hs⟩
  constructor
  · intro h s t z hs ht eq
    cases z with
    | inl u => exact (priv s u |>.mp hs).trans (priv t u |>.mp ht).symm
    | inr e =>
      obtain ⟨he,hs'⟩ := (shared s e).mp hs
      obtain ⟨_,ht'⟩ := (shared t e).mp ht
      rcases hs' with h₁|h₁ <;> rcases ht' with h₂|h₂ <;> subst s <;> subst t <;> try rfl
      all_goals first | exact False.elim (h e he eq) | exact False.elim (h e he eq.symm)
  · intro p e he eq
    exact loopless e he (p _ _ (.inr e) ((shared _ _).mpr ⟨he,Or.inl rfl⟩)
      ((shared _ _).mpr ⟨he,Or.inr rfl⟩) eq)

/-- A topologically ordered Boolean circuit. Wire zero is the most recently
computed gate. A gate can read a padded binary start bit, a label bit, or earlier
wires. NAND and constants suffice for arbitrary Boolean logic. -/
inductive Gate (n width wires : Nat) where
  | literal (b : Bool)
  | startBit (j : Fin n)
  | labelBit (j : Fin width)
  | nand (a b : Fin wires)

inductive Circuit (n width : Nat) : Nat → Type where
  | empty : Circuit n width 0
  | push {g} (priorCircuit : Circuit n width g) (gate : Gate n width g) : Circuit n width (g+1)

namespace Gate
def run (s : V n) (z : Fin w → Bool) (prior : Fin g → Bool) : Gate n w g → Bool
  | .literal b => b
  | .startBit j => s.val.testBit j.val
  | .labelBit j => z j
  | .nand a b => !(prior a && prior b)

def expr (s : V n) (label : Fin w → α) (wire : Fin g → α) : Gate n w g → Formula α
  | .literal b => const b
  | .startBit j => const (s.val.testBit j.val)
  | .labelBit j => var (label j)
  | .nand a b => neg (conj (var (wire a)) (var (wire b)))

private theorem expr_correct (gate : Gate n w g) (v : α → Bool) (s : V n)
    (label : Fin w → α) (wire : Fin g → α) :
    eval v (gate.expr s label wire) = gate.run s (v ∘ label) (v ∘ wire) := by
  cases gate <;> rfl
end Gate

namespace Circuit
def values (s : V n) (z : Fin w → Bool) : {g : Nat} → Circuit n w g → Fin g → Bool
  | _, .empty => Fin.elim0
  | _, .push priorCircuit gate =>
    let prev := priorCircuit.values s z
    Fin.cases (gate.run s z prev) prev


/-- Materialize every gate value once. This evaluator is useful for running
examples with shared wires; values above specifies their meaning by recursion. -/
def evaluate (s : V n) (z : Fin w → Bool) : {g : Nat} → Circuit n w g → Vector Bool g
  | _, .empty => #v[]
  | _, .push earlier gate =>
    let prev := earlier.evaluate s z
    let b := gate.run s z prev.get
    Vector.ofFn (Fin.cases b prev.get)

theorem evaluate_correct (C : Circuit n w g) (s : V n) (z : Fin w → Bool) :
    (C.evaluate s z).get = C.values s z := by
  induction C with
  | empty => exact funext fun j => Fin.elim0 j
  | push earlier gate ih =>
    funext j
    change (Vector.ofFn _)[j.val]'j.isLt = _
    rw [Vector.getElem_ofFn]
    simp only [ih]
    rfl

/-- Tseitin gate constraints for a claimed trace; fan-out uses variable
references and never unfolds shared subcircuits. -/
def check (s : V n) (label : Fin w → α) :
    {g : Nat} → Circuit n w g → (Fin g → α) → Formula α
  | _, .empty, _ => const true
  | _, .push priorCircuit gate, wire =>
    let prev := fun j => wire j.succ
    conj (priorCircuit.check s label prev) (eqv (var (wire 0)) (gate.expr s label prev))

theorem check_correct (C : Circuit n w g) (s : V n) (v : α → Bool)
    (label : Fin w → α) (wire : Fin g → α) :
    eval v (C.check s label wire) = true ↔ (v ∘ wire) = C.values s (v ∘ label) := by
  induction C with
  | empty =>
    exact ⟨fun _ => funext (fun i => Fin.elim0 i),fun _ => rfl⟩
  | push priorCircuit gate ih =>
    simp only [check,eval,Bool.and_eq_true,ih,eval_eqv,Gate.expr_correct]
    constructor
    · rintro ⟨prev,first⟩
      funext i
      exact Fin.cases (by rw [prev] at first; exact first)
        (fun j => congrFun prev j) i
    · intro allv
      have prev : (v ∘ fun j => wire j.succ) = priorCircuit.values s (v ∘ label) :=
        funext fun j => congrFun allv j.succ
      exact ⟨prev, by rw [prev]; exact congrFun allv 0⟩

theorem check_size (C : Circuit n w g) (s : V n) (label : Fin w → α) (wire : Fin g → α) :
    (C.check s label wire).size ≤ 1+18*g := by
  induction C with
  | empty => simp [check,size]
  | push priorCircuit gate ih =>
    specialize ih (fun j => wire j.succ)
    cases gate <;> simp [check,eqv,imp,Gate.expr,size,Nat.mul_succ] at * <;> omega
end Circuit

/-- Universal variables consist of one label and one gate trace per listed start.
The only trace satisfying all gate equations is the actual evaluation trace. -/
abbrev Challenge (n w g : Nat) := Sum (Fin w) (V n × Fin g)
abbrev MatrixVar (n w g : Nat) := Sum (CertVar n) (Challenge n w g)
private def lab (j : Fin w) : MatrixVar n w g := .inr (.inl j)
private def wire (s : V n) (j : Fin g) : MatrixVar n w g := .inr (.inr (s,j))

def compactMatrix (f : V n → V n) (C : Circuit n w g) (output : Fin g) :
    Formula (MatrixVar n w g) :=
  conj (rules Sum.inl f)
    (imp (each n fun s => C.check s lab (wire s))
      (each n fun r => each n fun s => each n fun t =>
        imp (conj (var (wire s output)) (var (wire t output))) (separate Sum.inl r s t)))

/-- Standard two-block quantified Boolean formula truth. -/
def QSAT₂ (matrix : Formula (Sum E U)) : Prop :=
  ∃ a : E → Bool, ∀ u : U → Bool, eval (Sum.elim a u) matrix = true

theorem circuit_labels_reduce_to_QSAT₂ (f : V n → V n) (C : Circuit n w g) (output : Fin g) :
    CanReadStart f (fun s z => C.values s z output = true) (0 : Fin 3) ↔
    QSAT₂ (compactMatrix f C output) := by
  change Feasible f _ ↔ _
  rw [certificate_iff]
  apply exists_congr
  intro a
  have spec (u : Challenge n w g → Bool) :
      eval (Sum.elim a u) (compactMatrix f C output) = true ↔ Valid a f ∧
      ((∀ s, (fun j => u (.inr (s,j))) = C.values s (fun j => u (.inl j))) →
       ∀ r s t, u (.inr (s,output)) = true ∧ u (.inr (t,output)) = true → Apart a r s t) := by
    simp only [compactMatrix,eval,Bool.and_eq_true,rules_spec,eval_imp,eval_each,
      Circuit.check_correct,separate_spec]
    rfl
  constructor
  · rintro ⟨valid,apart⟩ u
    apply (spec u).mpr
    refine ⟨valid,?_⟩
    intro consistent r s t h
    exact apart r s t _ ((congrFun (consistent s) output).symm.trans h.1)
      ((congrFun (consistent t) output).symm.trans h.2)
  · intro h
    refine ⟨((spec _).mp (h (fun _ => false))).1, ?_⟩
    intro r s t z hs ht
    let u : Challenge n w g → Bool := Sum.elim z (fun (x,j) => C.values x z j)
    exact ((spec u).mp (h u)).2 (fun _ => rfl) r s t ⟨hs,ht⟩

/-- Explicit polynomial for the quantified matrix, in the number n of listed
states and the number g of gates. Universal label width is counted separately. -/
theorem compact_matrix_bound (f : V n → V n) (C : Circuit n w g) (output : Fin g) :
    (compactMatrix f C output).size ≤ 1+(1+n*(1+(3+n*17))) +
      (3+(1+n*(1+(1+18*g)))+(1+n*(1+(1+n*(1+(1+n*(1+37))))))) := by
  have hc := each_size (fun s => C.check s lab (wire s)) (fun s => C.check_size s _ _)
  let pair := fun (r s t : V n) => imp (conj (var (wire (w:=w) s output)) (var (wire t output)))
    (separate Sum.inl r s t)
  have hp (r s t : V n) : (pair r s t).size ≤ 37 := by
    have h := sep_size (α:=MatrixVar n w g) Sum.inl r s t
    simp [pair,imp,size] at *; omega
  have hbody := each_size (fun r => each n fun s => each n (pair r s))
    (fun r => each_size _ (fun s => each_size _ (hp r s)))
  have hr := rules_size (α:=MatrixVar n w g) Sum.inl f
  change 1+_+(1+(1+_+(1+_))) ≤ _
  dsimp only [pair] at hbody
  omega


/-- Finite Boolean assignments are supplied as ordinary bit strings. Lookup scans
the variable order and the string together. Missing positions default to false. -/
private def readWord [DecidableEq α] (x : α) : List α → List Bool → Bool
  | y::ys, b::bs => if x=y then b else readWord x ys bs
  | _, _ => false

private theorem read_encoded [DecidableEq α] (v : α → Bool) (xs : List α) (x : α)
    (h : x ∈ xs) : readWord x xs (xs.map v) = v x := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    by_cases e : x=y
    · simp [e,readWord]
    · simp [readWord,e,ih (by simpa [e] using h)]

private def certOrder (n : Nat) : List (CertVar n) :=
  (vertices n).flatMap fun r => (vertices n).flatMap fun s =>
    [(r,s,.region),(r,s,.low),(r,s,.high)]
private def challengeOrder (n w g : Nat) : List (Challenge n w g) :=
  (vertices w).map Sum.inl ++ (vertices n).flatMap fun s =>
    (vertices g).map fun j => .inr (s,j)

private theorem cert_listed (x : CertVar n) : x ∈ certOrder n := by
  rcases x with ⟨r,s,b⟩
  apply List.mem_flatMap.mpr
  refine ⟨r,listed _,List.mem_flatMap.mpr ⟨s,listed _,?_⟩⟩
  cases b <;> simp
private theorem challenge_listed (x : Challenge n w g) : x ∈ challengeOrder n w g := by
  cases x with
  | inl j => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j,listed _,rfl⟩))
  | inr p => exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨p.1,listed _,List.mem_map.mpr ⟨p.2,listed _,rfl⟩⟩))

private theorem flat_width (xs : List α) (p : α → List β) (k : Nat)
    (h : ∀ x, (p x).length = k) : (xs.flatMap p).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons,ih,h,Nat.succ_mul,Nat.add_comm]

def certificateWidth (n : Nat) := n*(n*3)
def challengeWidth (n w g : Nat) := w+n*g
private theorem cert_length (n : Nat) : (certOrder n).length = certificateWidth n := by
  unfold certOrder certificateWidth
  rw [flat_width (k:=n*3)]
  · simp [vertices]
  · intro r; rw [flat_width _ _ 3 (fun _ => rfl)]; simp [vertices]
private theorem challenge_length (n w g : Nat) :
    (challengeOrder n w g).length = challengeWidth n w g := by
  simp only [challengeOrder,challengeWidth,List.length_append,List.length_map]
  rw [flat_width _ _ g (by intro; simp [vertices])]
  simp [vertices]

/-- Executable on the successor table and incidence list, with finite integer
label IDs. Interning arbitrary explicitly listed labels preserves equality. -/
def explicitVerifier (table : Vector (V n) n) (rows : List (V n × Fin l)) (bits : List Bool) :=
  eval (fun x => readWord x (certOrder n) bits) (explicitSAT table.get rows)

theorem explicit_witness_bits (table : Vector (V n) n) (rows : List (V n × Fin l)) :
    CanReadStart table.get (fun s z => (s,z) ∈ rows) (0 : Fin 3) ↔
    ∃ bits : List Bool, bits.length = certificateWidth n ∧ explicitVerifier table rows bits = true := by
  rw [explicit_reduction_to_SAT]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨(certOrder n).map a, by simp [cert_length], ?_⟩
    simpa [explicitVerifier,read_encoded a _ _ (cert_listed _)] using h
  · rintro ⟨bits,_,h⟩
    exact ⟨_,h⟩

/-- The deterministic matrix takes ordinary existential and universal bit strings. -/
def compactVerifier (table : Vector (V n) n) (C : Circuit n w g) (output : Fin g)
    (bits universal : List Bool) :=
  eval (Sum.elim (fun x => readWord x (certOrder n) bits)
    (fun x => readWord x (challengeOrder n w g) universal)) (compactMatrix table.get C output)

theorem compact_quantified_bits (table : Vector (V n) n) (C : Circuit n w g) (output : Fin g) :
    CanReadStart table.get (fun s z => C.values s z output = true) (0 : Fin 3) ↔
    ∃ bits : List Bool, bits.length = certificateWidth n ∧
      ∀ universal : List Bool, universal.length = challengeWidth n w g →
        compactVerifier table C output bits universal = true := by
  rw [circuit_labels_reduce_to_QSAT₂]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨(certOrder n).map a,by simp [cert_length],?_⟩
    intro u _
    simpa [compactVerifier,read_encoded a _ _ (cert_listed _)] using
      h (fun x => readWord x (challengeOrder n w g) u)
  · rintro ⟨bits,_,h⟩
    refine ⟨fun x => readWord x (certOrder n) bits,?_⟩
    intro u
    simpa [compactVerifier,read_encoded u _ _ (challenge_listed _)] using
      h ((challengeOrder n w g).map u) (by simp [challenge_length])

/-- Count a visited syntax node and each comparison/termination in a sequential
variable lookup. The counter follows the executable evaluator, including both
branches of a conjunction. IDs are bounded tuples, never input-dependent code. -/
private def lookupRun [DecidableEq α] (x : α) : List α → List Bool → Bool × Nat
  | y::ys,b::bs => if x=y then (b,1) else
      let tail := lookupRun x ys bs
      (tail.1,1+tail.2)
  | _,_ => (false,1)

private theorem lookup_run_spec [DecidableEq α] (x : α) (xs : List α) (bs : List Bool) :
    (lookupRun x xs bs).1 = readWord x xs bs ∧ (lookupRun x xs bs).2 ≤ xs.length+1 := by
  induction xs generalizing bs with
  | nil => simp [lookupRun,readWord]
  | cons y ys ih =>
    cases bs with
    | nil => simp [lookupRun,readWord]
    | cons b bs =>
      specialize ih bs
      by_cases h : x=y <;> simp [lookupRun,readWord,h,ih.1] <;> omega

def matrixRun (lookup : α → Bool × Nat) : Formula α → Bool × Nat
  | .const b => (b,1)
  | .var x => let v := lookup x; (v.1,1+v.2)
  | .neg x => let v := matrixRun lookup x; (!v.1,1+v.2)
  | .conj x y =>
    let a := matrixRun lookup x
    let b := matrixRun lookup y
    (a.1 && b.1,1+a.2+b.2)

theorem matrix_run_spec (lookup : α → Bool × Nat) (v : α → Bool) (b : Nat)
    (h : ∀ x, (lookup x).1 = v x ∧ (lookup x).2 ≤ b) (m : Formula α) :
    (matrixRun lookup m).1 = eval v m ∧ (matrixRun lookup m).2 ≤ m.size*(1+b) := by
  induction m with
  | const => simp [matrixRun,eval,size]
  | var x => simpa [matrixRun,eval,size] using h x
  | neg x ih => simp [matrixRun,eval,size,ih.1,Nat.add_mul]; omega
  | conj x y ih jh => simp [matrixRun,eval,size,ih.1,jh.1,Nat.add_mul]; omega

theorem explicit_evaluation_bound (table : Vector (V n) n) (rows : List (V n × Fin l))
    (bits : List Bool) :
    let run := matrixRun (fun x => lookupRun x (certOrder n) bits) (explicitSAT table.get rows)
    run.1 = explicitVerifier table rows bits ∧ run.2 ≤
      (1+(1+n*(1+(3+n*17)))+(1+n*(1+(1+rows.length*(1+(1+rows.length*32)))))) *
      (1+(certificateWidth n+1)) := by
  have h := matrix_run_spec _ _ _ (fun x => lookup_run_spec x (certOrder n) bits)
    (explicitSAT table.get rows)
  exact ⟨h.1,Nat.le_trans (by simpa [cert_length] using h.2)
    (Nat.mul_le_mul_right _ (explicit_matrix_bound _ _))⟩

theorem compact_evaluation_bound (table : Vector (V n) n) (C : Circuit n w g) (output : Fin g)
    (bits universal : List Bool) :
    let lookup := Sum.elim (fun x => lookupRun x (certOrder n) bits)
      (fun x => lookupRun x (challengeOrder n w g) universal)
    let run := matrixRun lookup (compactMatrix table.get C output)
    run.1 = compactVerifier table C output bits universal ∧ run.2 ≤
      (1+(1+n*(1+(3+n*17))) +
        (3+(1+n*(1+(1+18*g)))+(1+n*(1+(1+n*(1+(1+n*(1+37)))))))) *
        (1+(certificateWidth n+challengeWidth n w g+1)) := by
  let look := Sum.elim (fun x => lookupRun x (certOrder n) bits)
    (fun x => lookupRun x (challengeOrder n w g) universal)
  let v := Sum.elim (fun x => readWord x (certOrder n) bits)
    (fun x => readWord x (challengeOrder n w g) universal)
  have work (x) : (look x).1 = v x ∧ (look x).2 ≤ certificateWidth n+challengeWidth n w g+1 := by
    cases x with
    | inl x =>
      have h := lookup_run_spec x (certOrder n) bits
      rw [cert_length] at h
      exact ⟨h.1,by change (lookupRun _ _ _).2 ≤ _; omega⟩
    | inr x =>
      have h := lookup_run_spec x (challengeOrder n w g) universal
      rw [challenge_length] at h
      exact ⟨h.1,by change (lookupRun _ _ _).2 ≤ _; omega⟩
  have h := matrix_run_spec look v _ work (compactMatrix table.get C output)
  exact ⟨h.1,Nat.le_trans h.2 (Nat.mul_le_mul_right _ (compact_matrix_bound _ _ _))⟩

/-- Compile a Boolean formula on start and label bits to the gate-list format.
The result retains the pre-existing wires; each connective adds at most two gates. -/
private abbrev InputBit (n w : Nat) := Sum (Fin n) (Fin w)
private def input (s : V n) (z : Fin w → Bool) : InputBit n w → Bool :=
  Sum.elim (fun j => s.val.testBit j.val) z

private structure Emission (base : Circuit n w g) (term : Formula (InputBit n w)) where
  count : Nat
  net : Circuit n w count
  result : Fin count
  keep : Fin g → Fin count
  preserves : ∀ s z j, net.values s z (keep j) = base.values s z j
  correct : ∀ s z, net.values s z result = eval (input s z) term
  bound : count ≤ g+2*term.size

private def emit (term : Formula (InputBit n w)) {g} (base : Circuit n w g) :
    Emission base term := by
  match term with
  | const b => exact ⟨g+1,base.push (.literal b),0,Fin.succ,fun _ _ _ => rfl,
      fun _ _ => rfl,by simp [size]⟩
  | var x =>
    cases x with
    | inl j => exact ⟨g+1,base.push (.startBit j),0,Fin.succ,fun _ _ _ => rfl,
        fun _ _ => rfl,by simp [size]⟩
    | inr j => exact ⟨g+1,base.push (.labelBit j),0,Fin.succ,fun _ _ _ => rfl,
        fun _ _ => rfl,by simp [size]⟩
  | neg x =>
    let a := emit x base
    refine ⟨a.count+1,a.net.push (.nand a.result a.result),0,fun j => (a.keep j).succ,
      a.preserves,?_,?_⟩
    · intro s z
      change (!(a.net.values s z a.result && a.net.values s z a.result)) = _
      simp [a.correct,eval]
    · have := a.bound; simp [size,Nat.mul_add]; omega
  | conj x y =>
    let a := emit x base
    let b := emit y a.net
    let negated := b.net.push (.nand (b.keep a.result) b.result)
    refine ⟨b.count+2,negated.push (.nand 0 0),0,fun j => (b.keep (a.keep j)).succ.succ,
      fun s z j => (b.preserves s z _).trans (a.preserves s z j),?_,?_⟩
    · intro s z
      change (!(negated.values s z 0 && negated.values s z 0)) = _
      have negval : negated.values s z 0 = !((eval (input s z) x) && eval (input s z) y) := by
        change (!(b.net.values s z (b.keep a.result) && b.net.values s z b.result)) = _
        rw [b.preserves,a.correct,b.correct]
      simp [negval,eval]
    · have := a.bound; have := b.bound; simp [size,Nat.mul_add]; omega

private def code (v : Fin l) (j : Fin l) := decide (v=j)
private def rowTerm (row : V n × Fin l) : Formula (InputBit n l) :=
  conj (each n fun j => eqv (var (.inl j)) (const (row.1.val.testBit j.val)))
       (each l fun j => eqv (var (.inr j)) (const (code row.2 j)))

private theorem row_correct (row : V n × Fin l) (s : V n) (z : Fin l → Bool) :
    eval (input s z) (rowTerm row) = true ↔ s = row.1 ∧ z = code row.2 := by
  simp only [rowTerm,eval,Bool.and_eq_true,eval_each,eval_eqv]
  change ((∀ j : Fin n, s.val.testBit j.val = row.1.val.testBit j.val) ∧
    (∀ j, z j = code row.2 j)) ↔ _
  constructor
  · rintro ⟨hb,hz⟩
    refine ⟨Fin.ext (Nat.eq_of_testBit_eq fun i => ?_),funext hz⟩
    by_cases h : i<n
    · exact hb ⟨i,h⟩
    · have pow := Nat.lt_two_pow_self (n:=i)
      rw [Nat.testBit_lt_two_pow (x:=s.val) (by omega : s.val < 2^i),
        Nat.testBit_lt_two_pow (x:=row.1.val) (by omega : row.1.val < 2^i)]
  · rintro ⟨e,rfl⟩; subst s; exact ⟨fun _ => rfl,fun _ => rfl⟩

private def tableTerm (rows : List (V n × Fin l)) : Formula (InputBit n l) :=
  neg (all rows fun row => neg (rowTerm row))
private theorem table_correct (rows : List (V n × Fin l)) (s : V n) (z : Fin l → Bool) :
    eval (input s z) (tableTerm rows) = true ↔ ∃ j, (s,j) ∈ rows ∧ z = code j := by
  classical
  change (!(eval _ (all rows _))) = true ↔ _
  rw [Bool.not_eq_true', ← Bool.not_eq_true,eval_all]
  simp only [eval,Bool.not_eq_true',← Bool.not_eq_true,row_correct,Classical.not_forall,Classical.not_imp,
    Classical.not_not]
  constructor
  · rintro ⟨⟨x,j⟩,h,e,rfl⟩
    exact ⟨j,e.symm ▸ h,rfl⟩
  · rintro ⟨j,h,e⟩; exact ⟨(s,j),h,rfl,e⟩

private theorem table_size (rows : List (V n × Fin l)) :
    (tableTerm rows).size ≤ 1+(1+rows.length*(1+(1+(1+(1+n*12)+(1+l*12))))) := by
  apply Nat.add_le_add_left _ 1
  apply size_all
  intro row
  have left := each_size (b:=11) (fun j : Fin n =>
    eqv (var (Sum.inl (β:=Fin l) j)) (const (row.1.val.testBit j.val))) (fun _ => by simp [eqv,imp,size])
  have right := each_size (b:=11) (fun j : Fin l =>
    eqv (var (Sum.inr (α:=Fin n) j)) (const (code row.2 j))) (fun _ => by simp [eqv,imp,size])
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left left 1) right) 1

/-- Construct a polynomial gate list for an explicit incidence table. Unused
binary labels admit no starts, and distinct one-hot codes cannot coincide. -/
def tableCircuit (rows : List (V n × Fin l)) :=
  let c := emit (tableTerm rows) Circuit.empty
  (⟨c.count,c.net,c.result⟩ : (g : Nat) × Circuit n l g × Fin g)

theorem table_circuit_gate_bound (rows : List (V n × Fin l)) :
    (tableCircuit rows).1 ≤ 2*(1+(1+rows.length*(1+(1+(1+(1+n*12)+(1+l*12)))))) :=
  Nat.le_trans (by simpa [tableCircuit] using (emit (tableTerm rows) Circuit.empty).bound)
    (Nat.mul_le_mul_left 2 (table_size rows))

theorem explicit_to_circuit (f : V n → V n) (rows : List (V n × Fin l)) :
    let C := tableCircuit rows
    CanReadStart f (fun s j => (s,j) ∈ rows) (0 : Fin 3) ↔
      CanReadStart f (fun s z => C.2.1.values s z C.2.2 = true) (0 : Fin 3) := by
  let c := emit (tableTerm rows) Circuit.empty
  have spec (s : V n) (z : Fin l → Bool) : c.net.values s z c.result = true ↔
      ∃ j, (s,j) ∈ rows ∧ z = code j := by rw [c.correct,table_correct]
  change Feasible f _ ↔ Feasible f (fun s z => c.net.values s z c.result = true)
  rw [certificate_iff,certificate_iff]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  constructor
  · intro h r s t z hs ht
    obtain ⟨j,hj,ez⟩ := (spec _ _).mp hs
    obtain ⟨k,hk,ek⟩ := (spec _ _).mp ht
    have same := congrFun (ez.symm.trans ek) j
    have eq : k=j := by simpa [code] using same.symm
    exact h r s t j hj (eq ▸ hk)
  · intro h r s t j hs ht
    exact h r s t (code j) ((spec _ _).mpr ⟨j,hs,rfl⟩) ((spec _ _).mpr ⟨j,ht,rfl⟩)

/-- Intern labels without an oracle. Use one name per listed occurrence of a
label (duplicate names with identical incidence sets are harmless). -/
def numberRows [DecidableEq Z] (rows : List (V n × Z)) : List (V n × Fin rows.length) :=
  (vertices rows.length).flatMap fun i =>
    (rows.filter fun p => p.2 = (rows.get i).2).map fun p => (p.1,i)

private theorem numbered_mem [DecidableEq Z] (rows : List (V n × Z)) (s : V n) (i : Fin rows.length) :
    (s,i) ∈ numberRows rows ↔ (s,(rows.get i).2) ∈ rows := by
  simp only [numberRows,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨j,_,⟨t,z⟩,⟨hz,ez⟩,eq⟩
    cases eq
    exact ez ▸ hz
  · intro h; exact ⟨i,listed _,(s,(rows.get i).2),⟨h,rfl⟩,rfl⟩

theorem numbered_count [DecidableEq Z] (rows : List (V n × Z)) :
    (numberRows rows).length ≤ rows.length*rows.length := by
  have bound (xs : List (Fin rows.length)) :
      (xs.flatMap fun i =>
        (rows.filter fun p => p.2 = (rows.get i).2).map fun p => (p.1,i)).length ≤
        xs.length*rows.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      have hf := List.length_filter_le (fun p : V n × Z => decide (p.2 = (rows.get x).2)) rows
      omega
  simpa [numberRows,vertices] using bound (vertices rows.length)

theorem renumber_feasible [DecidableEq Z] (f : V n → V n) (rows : List (V n × Z)) :
    CanReadStart f (fun s z => (s,z) ∈ rows) (0 : Fin 3) ↔
    CanReadStart f (fun s i => (s,i) ∈ numberRows rows) (0 : Fin 3) := by
  change Feasible f _ ↔ Feasible f _
  rw [certificate_iff,certificate_iff]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  constructor
  · intro h r s t i hs ht
    exact h r s t _ ((numbered_mem ..).mp hs) ((numbered_mem ..).mp ht)
  · intro h r s t z hs ht
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hs
    exact h r s t i ((numbered_mem ..).mpr (by rw [hi]; exact hs))
      ((numbered_mem ..).mpr (by rw [hi]; exact ht))

theorem graph_to_circuit_recorder (v : V n) (edges : List (Edge n))
    (loopless : ∀ e ∈ edges, e.1 ≠ e.2) :
    let C := tableCircuit (numberRows (graphRows edges))
    (∃ c : V n → Fin 3, ∀ e ∈ edges, c e.1 ≠ c e.2) ↔
    CanReadStart (fun _ => v) (fun s z => C.2.1.values s z C.2.2 = true) (0 : Fin 3) :=
  (graph_three_colour_reduction v edges loopless).trans
    ((renumber_feasible _ _).trans (explicit_to_circuit _ _))

#print axioms Circuit.evaluate_correct
#print axioms graph_three_colour_reduction
#print axioms graph_rows_count
#print axioms explicit_witness_bits
#print axioms explicit_matrix_bound
#print axioms explicit_evaluation_bound
#print axioms circuit_labels_reduce_to_QSAT₂
#print axioms compact_quantified_bits
#print axioms compact_matrix_bound
#print axioms compact_evaluation_bound
#print axioms graph_to_circuit_recorder
#print axioms numbered_count
#print axioms table_circuit_gate_bound
end HistoricalRecovery.Design
