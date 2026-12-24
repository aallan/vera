" Vera filetype settings

if exists("b:did_ftplugin")
	finish
endif
let b:did_ftplugin = 1

setlocal commentstring=--\ %s
setlocal comments=:--

" Undo the above when the filetype changes, so a buffer switched away from
" veralang does not keep Vera's comment leader.
let b:undo_ftplugin = 'setlocal commentstring< comments<'
