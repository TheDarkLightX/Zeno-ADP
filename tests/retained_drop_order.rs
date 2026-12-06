//! Observe destruction of requested summaries that are still live at a fold error.
use std::cell::RefCell;
use std::rc::Rc;
use zeno_adp::compiled;
use zeno_adp::fast::Fold;
use zeno_adp::{compiled_grammar, Error, Operator};

#[derive(Clone, Copy)]
struct Op(usize);

impl Operator for Op {
    fn arity(&self) -> usize {
        self.0
    }
}

compiled_grammar! {
    fn dependency_chain(input: u8) -> Op {
        prefix |tokens, start, end|;
        empty Base => Ok(Some(Op(0)));
        extend Step(prior) => Ok((prior + 1 == end && tokens[prior] == 1).then_some(Op(1)));
    }
}

struct Tracked {
    tag: usize,
    drops: Rc<RefCell<Vec<usize>>>,
}

impl Drop for Tracked {
    fn drop(&mut self) {
        self.drops.borrow_mut().push(self.tag);
    }
}

struct TrackDrops(Rc<RefCell<Vec<usize>>>);

impl Fold<Op> for TrackDrops {
    type Value = Tracked;

    fn apply<'a>(
        &self,
        _: &'a Op,
        mut children: impl Iterator<Item = &'a Tracked> + Clone,
    ) -> Result<Tracked, Error> {
        let tag = match children.next().map(|child| child.tag) {
            None => 0,
            Some(0) => 1,
            Some(_) => return Err(Error::Overflow),
        };
        Ok(Tracked {
            tag,
            drops: Rc::clone(&self.0),
        })
    }

    fn merge(&self, selected: &mut Option<Tracked>, next: Tracked) -> Result<(), Error> {
        assert!(selected.is_none());
        *selected = Some(next);
        Ok(())
    }
}

#[test]
fn retained_summaries_drop_in_rank_order_after_fold_error() {
    // Each call builds fresh maps with fresh hash seeds. On the hash-ordered
    // drop this test guards against, 16 of 40 measured calls (11/20 and 5/20)
    // dropped out of rank order, so 20 calls all pass by chance with
    // probability about 0.6^20 < 4e-5.
    const CALLS: usize = 20;
    const WANTED: [usize; 2] = [0, 1];
    let grammar = dependency_chain(&[1, 1]).unwrap();
    let mut wrong_order_calls = Vec::new();

    for call in 1..=CALLS {
        let drops = Rc::new(RefCell::new(Vec::new()));
        let mut observed = Vec::new();
        let result = compiled::tabulate_selected(
            &grammar,
            &TrackDrops(Rc::clone(&drops)),
            &WANTED,
            |rank, value| observed.push((rank, value.unwrap().tag)),
        );
        assert!(matches!(result, Err(Error::Overflow)), "call {call}");
        assert_eq!(observed, [(0, 0), (1, 1)], "call {call}");

        let drops = drops.borrow();
        println!("call={call} error=Overflow observed={observed:?} drops={drops:?}");
        if drops.as_slice() != WANTED {
            wrong_order_calls.push(call);
        }
    }

    assert!(
        wrong_order_calls.is_empty(),
        "expected drops {WANTED:?}; wrong drop order on calls {wrong_order_calls:?}"
    );
}
